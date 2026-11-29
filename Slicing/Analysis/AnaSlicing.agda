open import Data.Nat hiding (_+_; _⊔_; _≟_)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax; ∃-syntax) renaming (_×_ to _∧_)
open import Data.List using (_∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Core
open import Core.Typ.Lift using (_⇒ₛ_; _×ₛ_; _+ₛ_; ∀·ₛ;
                                  match⇒ₛ; dom⇒ₛ; cod⇒ₛ;
                                  match×ₛ; fst×ₛ'; snd×ₛ;
                                  match+ₛ; fst+ₛ'; snd+ₛ';
                                  match∀ₛ; body∀ₛ;
                                  unmatch⇒-min; unmatch×-min; unmatch+-min;
                                  unmatch⇒-min-cov; unmatch×-min-cov; unmatch+-min-cov;
                                  unmatch⇒-min-mono; unmatch×-min-mono; unmatch+-min-mono;
                                  unmatch⇒-min-least; unmatch×-min-least; unmatch+-min-least;
                                  unmatch⇒-min-□; unmatch×-min-□; unmatch+-min-□;
                                  ann-⇒-plain)
open import Core.Typ.Properties using (⊔-⇒-⊑; ⊔-+-⊑; ⊔-×-⊑; ⊔-∀-⊑; ⊔-mono-⊑; sub-⊑; ⊔-ann-⇒-⊑)
open import Core.Typ.Precision using (~-⊑-down)
open import Core.Typ.WellFormedness using (wf□; wf-⊑)
open import Core.Typ.Consistency using (~?₁; ~?₂)
open import Core.Assms.Precision using (shiftΓ-⊑; unshiftΓ-⊑; unshiftΓ-shiftΓ)
open import Semantics.Statics
open import Semantics.Graduality using (mode-⊑; ⇐mode-⊑; ⇒mode-⊑;
                                          static-gradual-syn; static-gradual-ana;
                                          static-gradual-syn-cls; static-gradual-ana-cls;
                                          syn-unicity; syn-precision)
open import Slicing.Synthesis.FixedAssmsSynthesis using
  (MinJointFixedAssmsSynSlice; joint-σ; joint-γ; joint-ψ; joint-syn; joint-valid;
   joint-σ-fixed-≡; fixed; fixed-min; joint; joint-min;
   FixedAssmsSynSlice; minJointFixedAssmsExists)
open import Slicing.Analysis.Analysis
open import Slicing.Analysis.AnaSliceCalc
-- Soundness and totality of the analysis slice calculi: bounded upward
-- lifts (lift-syn, lift-pos), extraction to AnaSlice / AnaPosSlice, and a
-- derivation for every classification and query.
-- POPL: §8.5 Calculating Analysis Slices.
module Slicing.Analysis.AnaSlicing where

private
  ⇒-inj-snd : ∀ {a b c d : Typ} → a ⇒ b ≡ c ⇒ d → b ≡ d
  ⇒-inj-snd refl = refl

  ×-inj-fst : ∀ {a b c d : Typ} → a × b ≡ c × d → a ≡ c
  ×-inj-fst refl = refl

  ×-inj-snd : ∀ {a b c d : Typ} → a × b ≡ c × d → b ≡ d
  ×-inj-snd refl = refl

  +-inj-fst : ∀ {a b c d : Typ} → a + b ≡ c + d → a ≡ c
  +-inj-fst refl = refl

  +-inj-snd : ∀ {a b c d : Typ} → a + b ≡ c + d → b ≡ d
  +-inj-snd refl = refl

  ∀-inj : ∀ {a b : Typ} → ∀· a ≡ ∀· b → a ≡ b
  ∀-inj refl = refl

  ⇒-inj-fst : ∀ {a b c d : Typ} → a ⇒ b ≡ c ⇒ d → a ≡ c
  ⇒-inj-fst refl = refl

  ⊑□-inv : ∀ {x : Typ} → x ⊑t □ → x ≡ □
  ⊑□-inv ⊑□ = refl

-- A sliced classification's root type is below any less-sliced one. TODO: move to more appropriate file
syn-cls-precision : ∀ {n Γ₁ Γ₂ C₁ C₂ τ_p₁ τ_p₂ n_f₁ n_f₂ Γ_f₁ Γ_f₂ m₁ m₂}
                  → Γ₁ ⊑ Γ₂ → C₁ ⊑c C₂ → mode-⊑ m₁ m₂
                  → n , Γ₁ ⊢ C₁ at synPos τ_p₁ ▷ n_f₁ , Γ_f₁ [ m₁ ]
                  → n , Γ₂ ⊢ C₂ at synPos τ_p₂ ▷ n_f₂ , Γ_f₂ [ m₂ ]
                  → τ_p₁ ⊑ τ_p₂
syn-cls-precision Γ⊑ ⊑○ (⇒mode-⊑ τ⊑) s○ s○ = τ⊑
syn-cls-precision Γ⊑ (⊑λ τ_h⊑ C⊑) m⊑ (sλ: _ cls₁) (sλ: _ cls₂)
  = ⊑⇒ τ_h⊑ (syn-cls-precision (⊑∷ τ_h⊑ Γ⊑) C⊑ m⊑ cls₁ cls₂)
syn-cls-precision Γ⊑ (⊑∘₁ C⊑ _) m⊑ (s∘₁ cls₁ eq₁ _) (s∘₁ cls₂ eq₂ _)
  with ⊔-⇒-⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) eq₂
... | _ , _ , eq₁' , _ , q
  rewrite ⇒-inj-snd (trans (sym eq₁') eq₁) = q
syn-cls-precision Γ⊑ (⊑∘₂ e⊑ _) m⊑ (s∘₂ D₁ eq₁ _) (s∘₂ D₂ eq₂ _)
  with static-gradual-syn Γ⊑ e⊑ D₂
... | _ , D₁' , τ⊑
  with refl ← syn-unicity D₁ D₁'
  with ⊔-⇒-⊑ τ⊑ eq₂
... | _ , _ , eq₁' , _ , q
  rewrite ⇒-inj-snd (trans (sym eq₁') eq₁) = q
syn-cls-precision Γ⊑ (⊑<>₁ C⊑ σ⊑) m⊑ (s<>₁ cls₁ eq₁ _) (s<>₁ cls₂ eq₂ _)
  with ⊔-∀-⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) eq₂
... | _ , eq₁' , q
  rewrite ∀-inj (trans (sym eq₁') eq₁) = sub-⊑ zero σ⊑ q
syn-cls-precision Γ⊑ (⊑&₁ C⊑ e⊑) m⊑ (s&₁ cls₁ d₁) (s&₁ cls₂ d₂)
  with static-gradual-syn Γ⊑ e⊑ d₂
... | _ , d₁' , τ⊑
  with refl ← syn-unicity d₁ d₁'
  = ⊑× (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) τ⊑
syn-cls-precision Γ⊑ (⊑&₂ e⊑ C⊑) m⊑ (s&₂ d₁ cls₁) (s&₂ d₂ cls₂)
  with static-gradual-syn Γ⊑ e⊑ d₂
... | _ , d₁' , τ⊑
  with refl ← syn-unicity d₁ d₁'
  = ⊑× τ⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂)
syn-cls-precision Γ⊑ (⊑ι₁ C⊑) m⊑ (sι₁ cls₁) (sι₁ cls₂)
  = ⊑+ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) ⊑□
syn-cls-precision Γ⊑ (⊑ι₂ C⊑) m⊑ (sι₂ cls₁) (sι₂ cls₂)
  = ⊑+ ⊑□ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂)
syn-cls-precision Γ⊑ (⊑case₀ C⊑ e₁⊑ e₂⊑) m⊑
                  (scase₀ cls₁ eq₁ d₁₁ d₂₁ con₁) (scase₀ cls₂ eq₂ d₁₂ d₂₂ con₂)
  with ⊔-+-⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) eq₂
... | _ , _ , eq₁' , p₁ , p₂
  with refl ← +-inj-fst (trans (sym eq₁') eq₁)
     | refl ← +-inj-snd (trans (sym eq₁') eq₁)
  with static-gradual-syn (⊑∷ p₁ Γ⊑) e₁⊑ d₁₂
     | static-gradual-syn (⊑∷ p₂ Γ⊑) e₂⊑ d₂₂
... | _ , d₁₁' , τ₁⊑ | _ , d₂₁' , τ₂⊑
  with refl ← syn-unicity d₁₁ d₁₁'
     | refl ← syn-unicity d₂₁ d₂₁'
  = ⊔-mono-⊑ con₂ τ₁⊑ τ₂⊑
syn-cls-precision Γ⊑ (⊑case₁ e⊑ C⊑ e'⊑) m⊑
                  (scase₁ D₁ eq₁ cls₁ d₂₁ con₁) (scase₁ D₂ eq₂ cls₂ d₂₂ con₂)
  with static-gradual-syn Γ⊑ e⊑ D₂
... | _ , D₁' , τ⊑
  with refl ← syn-unicity D₁ D₁'
  with ⊔-+-⊑ τ⊑ eq₂
... | _ , _ , eq₁' , p₁ , p₂
  with refl ← +-inj-fst (trans (sym eq₁') eq₁)
     | refl ← +-inj-snd (trans (sym eq₁') eq₁)
  with static-gradual-syn (⊑∷ p₂ Γ⊑) e'⊑ d₂₂
... | _ , d₂₁' , τ₂⊑
  with refl ← syn-unicity d₂₁ d₂₁'
  = ⊔-mono-⊑ con₂ (syn-cls-precision (⊑∷ p₁ Γ⊑) C⊑ m⊑ cls₁ cls₂) τ₂⊑
syn-cls-precision Γ⊑ (⊑case₂ e⊑ e'⊑ C⊑) m⊑
                  (scase₂ D₁ eq₁ d₁₁ cls₁ con₁) (scase₂ D₂ eq₂ d₁₂ cls₂ con₂)
  with static-gradual-syn Γ⊑ e⊑ D₂
... | _ , D₁' , τ⊑
  with refl ← syn-unicity D₁ D₁'
  with ⊔-+-⊑ τ⊑ eq₂
... | _ , _ , eq₁' , p₁ , p₂
  with refl ← +-inj-fst (trans (sym eq₁') eq₁)
     | refl ← +-inj-snd (trans (sym eq₁') eq₁)
  with static-gradual-syn (⊑∷ p₁ Γ⊑) e'⊑ d₁₂
... | _ , d₁₁' , τ₁⊑
  with refl ← syn-unicity d₁₁ d₁₁'
  = ⊔-mono-⊑ con₂ τ₁⊑ (syn-cls-precision (⊑∷ p₂ Γ⊑) C⊑ m⊑ cls₁ cls₂)
syn-cls-precision Γ⊑ (⊑π₁ C⊑) m⊑ (sπ₁ cls₁ eq₁) (sπ₁ cls₂ eq₂)
  with ⊔-×-⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) eq₂
... | _ , _ , eq₁' , pa , _
  rewrite ×-inj-fst (trans (sym eq₁') eq₁) = pa
syn-cls-precision Γ⊑ (⊑π₂ C⊑) m⊑ (sπ₂ cls₁ eq₁) (sπ₂ cls₂ eq₂)
  with ⊔-×-⊑ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) eq₂
... | _ , _ , eq₁' , _ , pb
  rewrite ×-inj-snd (trans (sym eq₁') eq₁) = pb
syn-cls-precision Γ⊑ (⊑Λ C⊑) m⊑ (sΛ cls₁) (sΛ cls₂)
  = ⊑∀ (syn-cls-precision (shiftΓ-⊑ Γ⊑) C⊑ m⊑ cls₁ cls₂)
syn-cls-precision Γ⊑ (⊑def₁ C⊑ e⊑) m⊑ (sdef₁ cls₁ d₁) (sdef₁ cls₂ d₂)
  with static-gradual-syn (⊑∷ (syn-cls-precision Γ⊑ C⊑ m⊑ cls₁ cls₂) Γ⊑) e⊑ d₂
... | _ , d₁' , τ⊑
  with refl ← syn-unicity d₁ d₁' = τ⊑
syn-cls-precision Γ⊑ (⊑def₂ e⊑ C⊑) m⊑ (sdef₂ D₁ cls₁) (sdef₂ D₂ cls₂)
  with static-gradual-syn Γ⊑ e⊑ D₂
... | _ , D₁' , τ'⊑
  with refl ← syn-unicity D₁ D₁'
  = syn-cls-precision (⊑∷ τ'⊑ Γ⊑) C⊑ m⊑ cls₁ cls₂

-- A classification of a context slice at an analysis position is backed by a
-- synthesis-position classification with the same focus mode whenever the
-- original context has a synthesis classification.  The pure-analysis path
-- to a○ is impossible because its mode cannot be below the s○ mode.
ana-cls-to-syn : ∀ {n Γ Γ₀ κ C n_f Γ_f τ_a n_f₀ Γ_f₀ τ_p₀ m m₀}
  → Γ ⊑a Γ₀ → κ ⊑c C
  → mode-⊑ m m₀
  → n , Γ₀ ⊢ C at synPos τ_p₀ ▷ n_f₀ , Γ_f₀ [ m₀ ]
  → n , Γ ⊢ κ at anaPos τ_a ▷ n_f , Γ_f [ m ]
  → ∃[ ψ ] (n , Γ ⊢ κ at synPos ψ ▷ n_f , Γ_f [ m ])

ana-cls-to-syn Γ⊑ ⊑○ () s○ a○

ana-cls-to-syn Γ⊑ (⊑λu _) m⊑ () (aλ⇒ _ _)

ana-cls-to-syn Γ⊑ κ⊑ m⊑ Cls₀ (aSub scls con) =
  _ , scls

ana-cls-to-syn Γ⊑ (⊑λ t⊑τa κ₁⊑) m⊑ (sλ: wf₀ cls₀) (aλ: con_r eq_r wf_r acls')
  with ana-cls-to-syn (⊑∷ t⊑τa Γ⊑) κ₁⊑ m⊑ cls₀ acls'
... | _ , cls₁ =
      _ , sλ: wf_r cls₁

ana-cls-to-syn Γ⊑ (⊑ι₁ κ₁⊑) m⊑ (sι₁ cls₀) (aι₁ eq_r acls')
  with ana-cls-to-syn Γ⊑ κ₁⊑ m⊑ cls₀ acls'
... | _ , cls₁ =
      _ , sι₁ cls₁

ana-cls-to-syn Γ⊑ (⊑ι₂ κ₁⊑) m⊑ (sι₂ cls₀) (aι₂ eq_r acls')
  with ana-cls-to-syn Γ⊑ κ₁⊑ m⊑ cls₀ acls'
... | _ , cls₁ =
      _ , sι₂ cls₁

ana-cls-to-syn Γ⊑ (⊑&₁ κ₁⊑ σ₂⊑) m⊑ (s&₁ cls₀ d₀) (a&₁ eq_r acls' d_r)
  with ana-cls-to-syn Γ⊑ κ₁⊑ m⊑ cls₀ acls'
     | static-gradual-syn Γ⊑ σ₂⊑ d₀
... | _ , cls₁ | _ , d₂' , _ =
      _ , s&₁ cls₁ d₂'

ana-cls-to-syn Γ⊑ (⊑&₂ σ₁⊑ κ₁⊑) m⊑ (s&₂ d₀ cls₀) (a&₂ eq_r d_r acls')
  with ana-cls-to-syn Γ⊑ κ₁⊑ m⊑ cls₀ acls'
     | static-gradual-syn Γ⊑ σ₁⊑ d₀
... | _ , cls₁ | _ , d₁' , _ =
      _ , s&₂ d₁' cls₁

ana-cls-to-syn Γ⊑ (⊑case₀ κ₀⊑ σ₁⊑ σ₂⊑) m⊑
  (scase₀ cls₀ eq₀ d₁₀ d₂₀ con₀) (acase₀ cls_r eq_r d₁_r d₂_r)
  with ⊔-+-⊑ (syn-cls-precision Γ⊑ κ₀⊑ m⊑ cls_r cls₀) eq₀
... | _ , _ , eq'' , pa , pb
  with refl ← +-inj-fst (trans (sym eq'') eq_r)
     | refl ← +-inj-snd (trans (sym eq'') eq_r)
  with static-gradual-syn (⊑∷ pa Γ⊑) σ₁⊑ d₁₀
     | static-gradual-syn (⊑∷ pb Γ⊑) σ₂⊑ d₂₀
... | _ , d₁' , τ₁⊑ | _ , d₂' , τ₂⊑ =
      _ , scase₀ cls_r eq_r d₁' d₂' (~-⊑-down con₀ τ₁⊑ τ₂⊑)

ana-cls-to-syn Γ⊑ (⊑case₁ σ₀⊑ κ₁⊑ σ₂⊑) m⊑ (scase₁ D₀ eq₀ cls₀ d₀ con₀) (acase₁ D_r eq_r acls' d_r)
  with static-gradual-syn Γ⊑ σ₀⊑ D₀
... | _ , D₀' , τ₀⊑
  with refl ← syn-unicity D_r D₀'
  with ⊔-+-⊑ τ₀⊑ eq₀
... | _ , _ , eq'' , pa , pb
  with refl ← +-inj-fst (trans (sym eq'') eq_r)
  with refl ← +-inj-snd (trans (sym eq'') eq_r)
  with ana-cls-to-syn (⊑∷ pa Γ⊑) κ₁⊑ m⊑ cls₀ acls'
     | static-gradual-syn (⊑∷ pb Γ⊑) σ₂⊑ d₀
... | _ , cls₁ | _ , d₂' , ϕ₂⊑ =
      _ ,
      scase₁ D_r eq_r cls₁ d₂'
        (~-⊑-down con₀ (syn-cls-precision (⊑∷ pa Γ⊑) κ₁⊑ m⊑ cls₁ cls₀) ϕ₂⊑)

ana-cls-to-syn Γ⊑ (⊑case₂ σ₀⊑ σ₁⊑ κ₁⊑) m⊑ (scase₂ D₀ eq₀ d₀ cls₀ con₀) (acase₂ D_r eq_r d_r acls')
  with static-gradual-syn Γ⊑ σ₀⊑ D₀
... | _ , D₀' , τ₀⊑
  with refl ← syn-unicity D_r D₀'
  with ⊔-+-⊑ τ₀⊑ eq₀
... | _ , _ , eq'' , pa , pb
  with refl ← +-inj-fst (trans (sym eq'') eq_r)
  with refl ← +-inj-snd (trans (sym eq'') eq_r)
  with ana-cls-to-syn (⊑∷ pb Γ⊑) κ₁⊑ m⊑ cls₀ acls'
     | static-gradual-syn (⊑∷ pa Γ⊑) σ₁⊑ d₀
... | _ , cls₁ | _ , d₁' , ϕ₁⊑ =
      _ ,
      scase₂ D_r eq_r d₁' cls₁
        (~-⊑-down con₀ ϕ₁⊑ (syn-cls-precision (⊑∷ pb Γ⊑) κ₁⊑ m⊑ cls₁ cls₀))

ana-cls-to-syn Γ⊑ (⊑def₁ κ₁⊑ σ₂⊑) m⊑ (sdef₁ cls₀ d₀) (adef₁ scls' d_r)
  with static-gradual-syn
         (⊑∷ (syn-cls-precision Γ⊑ κ₁⊑ m⊑ scls' cls₀) Γ⊑) σ₂⊑ d₀
... | _ , d₂' , _ =
      _ , sdef₁ scls' d₂'

ana-cls-to-syn Γ⊑ (⊑def₂ σ₁⊑ κ₁⊑) m⊑ (sdef₂ D₀ cls₀) (adef₂ D_r acls')
  with static-gradual-syn Γ⊑ σ₁⊑ D₀
... | _ , D₀' , τ'⊑
  with refl ← syn-unicity D_r D₀'
  with ana-cls-to-syn (⊑∷ τ'⊑ Γ⊑) κ₁⊑ m⊑ cls₀ acls'
... | _ , cls₁ =
      _ , sdef₂ D_r cls₁

-- Bounded upward lifts: a calculus derivation classifies its context slice κ
-- under any assumption slice above γ (and, at analysis positions, any outer
-- type above υ_outer), with a focus above the query.
mutual
  lift-syn : ∀ {n Γ₀ C n_f Γ τ τ_p}
               {Cls : n , Γ₀ ⊢ C at synPos τ_p ▷ n_f , Γ [ ⇐mode τ ]}
               {υ : ⌊ τ ⌋} {κ : ⌊ C ⌋} {γ : ⌊ Γ₀ ⌋}
           → Cls ◂ υ ⤳ κ ⊣ γ
           → (Γ'' : ⌊ Γ₀ ⌋) → γ ⊑ₛ Γ''
           → Σ[ ψ_p ∈ ⌊ τ_p ⌋ ] Σ[ ϕ ∈ ⌊ τ ⌋ ] (υ ⊑ₛ ϕ) ∧ ∃[ n' ] ∃[ Γ' ]
               (n , Γ'' .↓ ⊢ κ .↓ at synPos (ψ_p .↓) ▷ n' , Γ' [ ⇐mode (ϕ .↓) ])

  lift-pos : ∀ {n Γ₀ C n_f Γ τ τ_p}
               {Cls : n , Γ₀ ⊢ C at anaPos τ_p ▷ n_f , Γ [ ⇐mode τ ]}
               {υ : ⌊ τ ⌋} {κ : ⌊ C ⌋} {υ_outer : ⌊ τ_p ⌋} {γ : ⌊ Γ₀ ⌋}
           → Cls ◂ υ ⤳ κ ⇓ υ_outer ⊣ γ
           → (Γ'' : ⌊ Γ₀ ⌋) → γ ⊑ₛ Γ''
           → (υ_p : ⌊ τ_p ⌋) → υ_outer ⊑ₛ υ_p
           → Σ[ ϕ ∈ ⌊ τ ⌋ ] (υ ⊑ₛ ϕ) ∧ ∃[ n' ] ∃[ Γ' ]
               (n , Γ'' .↓ ⊢ κ .↓ at anaPos (υ_p .↓) ▷ n' , Γ' [ ⇐mode (ϕ .↓) ])

  lift-syn {Cls = Cls} min□ Γ'' _
    with static-gradual-syn-cls (Γ'' .proof) ((⊥ₛ {a = _}) .proof) Cls
  ... | _ , _ , _ , _ , ψ_p⊑ , _ , ⇐mode-⊑ ϕ⊑ , cls =
        ↑ ψ_p⊑ , ↑ ϕ⊑ , ⊑□ , _ , _ , cls

  lift-syn (minSι₁ c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ψ_p +ₛ ⊥ₛ , ϕ , υ⊑ϕ , _ , _ , sι₁ cls

  lift-syn (minSι₂ c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ⊥ₛ +ₛ ψ_p , ϕ , υ⊑ϕ , _ , _ , sι₂ cls

  lift-syn (minS&₁ c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ψ_p ×ₛ ⊥ₛ , ϕ , υ⊑ϕ , _ , _ , s&₁ cls ⇑□

  lift-syn (minS&₂ c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ⊥ₛ ×ₛ ψ_p , ϕ , υ⊑ϕ , _ , _ , s&₂ ⇑□ cls

  lift-syn (minSπ₁ {eq = eq} c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        fst×ₛ' ψ_p eq , ϕ , υ⊑ϕ , _ , _ , sπ₁ cls (match×ₛ ψ_p eq)

  lift-syn (minSπ₂ {eq = eq} c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        snd×ₛ ψ_p eq , ϕ , υ⊑ϕ , _ , _ , sπ₂ cls (match×ₛ ψ_p eq)

  lift-syn (minS∘₁ {eq = eq} c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        cod⇒ₛ ψ_p eq , ϕ , υ⊑ϕ , _ , _ , s∘₁ cls (match⇒ₛ ψ_p eq) (⇓Sub ⇑□ ~?₁)

  lift-syn (minS<>₁ {eq = eq} c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ↑ (sub-⊑ zero ⊑□ (body∀ₛ ψ_p eq .proof)) , ϕ , υ⊑ϕ , _ , _ ,
        s<>₁ cls (match∀ₛ ψ_p eq) wf□

  lift-syn (minSλ: {wf = wf} {ϕ₁ = ϕ₁} c) Γ'' γ⊑
    with lift-syn c (ϕ₁ ∷ₛ Γ'') (⊑∷ (⊑.refl {A = Typ}) γ⊑)
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ₁ ⇒ₛ ψ_p , ϕ , υ⊑ϕ , _ , _ , sλ: (wf-⊑ wf (ϕ₁ .proof)) cls

  lift-syn (minS∘₂ {τ₀ = τ₀} {D₁ = D₁} {eq = eq} {υ_outer = υ_outer} {γ' = γ'} cₚ f) Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₁
  ... | ψγ | dγ | q⊑ψγ | ψ'' , d'' , ψ''⊑τ₀
    with unmatch⇒-min-cov τ₀ eq υ_outer ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
              (syn-precision
                 (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ') γ⊑)
                 (⊑.refl {A = Exp}) d'' dγ))
           (match⇒ₛ (_ isSlice ψ''⊑τ₀) eq)
  ... | υ_outer⊑dom , _
    with lift-pos cₚ Γ'' (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ') γ⊑)
           (dom⇒ₛ (_ isSlice ψ''⊑τ₀) eq) υ_outer⊑dom
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        cod⇒ₛ (_ isSlice ψ''⊑τ₀) eq , ϕ , υ⊑ϕ , _ , _ ,
        s∘₂ d'' (match⇒ₛ (_ isSlice ψ''⊑τ₀) eq) cls

  lift-syn (minSΛ {γ' = γ'} c) Γ'' γ⊑
    with lift-syn c (shiftΓₛ Γ'')
           (⊑.trans {A = Assms}
              (⊑.reflexive {A = Assms} (sym (shift-unshiftΓ (γ' .↓) (γ' .proof))))
              (shiftΓ-⊑ γ⊑))
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ∀·ₛ ψ_p , ϕ , υ⊑ϕ , _ , _ , sΛ cls

  lift-syn (minSdef₁ c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ⊥ₛ , ϕ , υ⊑ϕ , _ , _ , sdef₁ cls ⇑□

  lift-syn (minSdef₂ {τ' = τ'} {D = D} {ς = ς} {γ₂ = γ₂} c f) Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | ς⊑ψγ | ψ'' , d'' , ψ''⊑τ'
    with lift-syn c ((_ isSlice ψ''⊑τ') ∷ₛ Γ'')
           (⊑∷ (⊑.trans {A = Typ} ς⊑ψγ
                  (syn-precision
                     (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                     (⊑.refl {A = Exp}) d'' dγ))
               (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ψ_p , ϕ , υ⊑ϕ , _ , _ , sdef₂ d'' cls

  lift-syn (minScase₀ {eq = eq} c) Γ'' γ⊑
    with lift-syn c Γ'' γ⊑
  ... | ψ₀ , ϕ , υ⊑ϕ , _ , _ , cls =
        ⊥ₛ , ϕ , υ⊑ϕ , _ , _ ,
        scase₀ cls (match+ₛ ψ₀ eq) ⇑□ ⇑□ ~?₁

  lift-syn (minScase₁ {τ₀ = τ₀} {D = D} {eq = eq} {con = con} {ς₁ = ς₁} {γ₁ = γ₁} c f) Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | q⊑ψγ | ψ₀'' , d₀'' , ψ₀''⊑τ₀
    with unmatch+-min-cov τ₀ eq ς₁ ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
              (syn-precision
                 (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑)
                 (⊑.refl {A = Exp}) d₀'' dγ))
           (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq)
  ... | ς₁⊑fst , _
    with lift-syn c ((fst+ₛ' (_ isSlice ψ₀''⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ ς₁⊑fst (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑))
  ... | ψ₁' , ϕ , υ⊑ϕ , _ , _ , cls =
        ↑ (⊔-mono-⊑ con (ψ₁' .proof) ⊑□) , ϕ , υ⊑ϕ , _ , _ ,
        scase₁ d₀'' (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq) cls ⇑□ ~?₁

  lift-syn (minScase₂ {τ₀ = τ₀} {D = D} {eq = eq} {con = con} {ς₂ = ς₂} {γ₂ = γ₂} c f) Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | q⊑ψγ | ψ₀'' , d₀'' , ψ₀''⊑τ₀
    with unmatch+-min-cov τ₀ eq ⊥ₛ ς₂
           (⊑.trans {A = Typ} q⊑ψγ
              (syn-precision
                 (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                 (⊑.refl {A = Exp}) d₀'' dγ))
           (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq)
  ... | _ , ς₂⊑snd
    with lift-syn c ((snd+ₛ' (_ isSlice ψ₀''⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ ς₂⊑snd (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
  ... | ψ₂' , ϕ , υ⊑ϕ , _ , _ , cls =
        ↑ (⊔-mono-⊑ con ⊑□ (ψ₂' .proof)) , ϕ , υ⊑ϕ , _ , _ ,
        scase₂ d₀'' (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq) ⇑□ cls ~?₂

  lift-pos {Cls = Cls} min□Pos Γ'' _ υ_p _
    with static-gradual-ana-cls (Γ'' .proof) ((⊥ₛ {a = _}) .proof) (υ_p .proof) Cls
  ... | _ , _ , _ , _ , ⇐mode-⊑ ϕ⊑ , cls =
        ↑ ϕ⊑ , ⊑□ , _ , _ , cls

  lift-pos (minA○ υ) Γ'' _ υ_p υ⊑υ_p =
    υ_p , υ⊑υ_p , _ , _ , a○

  lift-pos (minASub {con = con} c) Γ'' γ⊑ υ_p _
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , aSub cls (~-⊑-down con (υ_p .proof) (ψ_p .proof))

  lift-pos (minAι₁ {τ = τ} {eq = eq} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with unmatch+-min-cov τ eq υ_b ⊥ₛ υo⊑ (match+ₛ υ_p eq)
  ... | υ_b⊑fst , _
    with lift-pos c Γ'' γ⊑ (fst+ₛ' υ_p eq) υ_b⊑fst
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , aι₁ (match+ₛ υ_p eq) cls

  lift-pos (minAι₂ {τ = τ} {eq = eq} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with unmatch+-min-cov τ eq ⊥ₛ υ_b υo⊑ (match+ₛ υ_p eq)
  ... | _ , υ_b⊑snd
    with lift-pos c Γ'' γ⊑ (snd+ₛ' υ_p eq) υ_b⊑snd
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , aι₂ (match+ₛ υ_p eq) cls

  lift-pos (minA&₁ {τ = τ} {eq = eq} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with unmatch×-min-cov τ eq υ_b ⊥ₛ υo⊑ (match×ₛ υ_p eq)
  ... | υ_b⊑fst , _
    with lift-pos c Γ'' γ⊑ (fst×ₛ' υ_p eq) υ_b⊑fst
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , a&₁ (match×ₛ υ_p eq) cls (⇓Sub ⇑□ ~?₁)

  lift-pos (minA&₂ {τ = τ} {eq = eq} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with unmatch×-min-cov τ eq ⊥ₛ υ_b υo⊑ (match×ₛ υ_p eq)
  ... | _ , υ_b⊑snd
    with lift-pos c Γ'' γ⊑ (snd×ₛ υ_p eq) υ_b⊑snd
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , a&₂ (match×ₛ υ_p eq) (⇓Sub ⇑□ ~?₁) cls

  lift-pos (minAλ⇒ {τ = τ} {eq = eq} {ς₁ = ς₁} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with unmatch⇒-min-cov τ eq ς₁ υ_b υo⊑ (match⇒ₛ υ_p eq)
  ... | ς₁⊑dom , υ_b⊑cod
    with lift-pos c ((dom⇒ₛ υ_p eq) ∷ₛ Γ'') (⊑∷ ς₁⊑dom γ⊑) (cod⇒ₛ υ_p eq) υ_b⊑cod
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , aλ⇒ (match⇒ₛ υ_p eq) cls

  lift-pos (minAλ: {τ = τ} {τ₁ = τ₁} {con = con} {eq = eq} {wf = wf} {ς₁ = ς₁} {υ_b = υ_b} c) Γ'' γ⊑ υ_p υo⊑
    with ⊔-ann-⇒-⊑ (υ_p .proof) (ς₁ .proof) eq
  ... | _ , b_p , eq_p , b_p⊑τ₂
    with unmatch⇒-min-cov τ (proj₂ (ann-⇒-plain {τ} {τ₁} eq)) ⊥ₛ υ_b υo⊑
           (proj₂ (ann-⇒-plain {υ_p .↓} {ς₁ .↓} eq_p))
  ... | _ , υ_b⊑b_p
    with lift-pos c (ς₁ ∷ₛ Γ'') (⊑∷ (⊑.refl {A = Typ}) γ⊑) (_ isSlice b_p⊑τ₂) υ_b⊑b_p
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ ,
        aλ: (~-⊑-down con (υ_p .proof) (⊑⇒ (ς₁ .proof) ⊑□)) eq_p (wf-⊑ wf (ς₁ .proof)) cls

  lift-pos (minAdef₁ c) Γ'' γ⊑ υ_p _
    with lift-syn c Γ'' γ⊑
  ... | ψ_p , ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , adef₁ cls (⇓Sub ⇑□ ~?₁)

  lift-pos (minAdef₂ {τ' = τ'} {D = D} {ς = ς} {γ₂ = γ₂} c f) Γ'' γ⊑ υ_p υo⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | ς⊑ψγ | ψ'' , d'' , ψ''⊑τ'
    with lift-pos c ((_ isSlice ψ''⊑τ') ∷ₛ Γ'')
           (⊑∷ (⊑.trans {A = Typ} ς⊑ψγ
                  (syn-precision
                     (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                     (⊑.refl {A = Exp}) d'' dγ))
               (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
           υ_p υo⊑
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ , adef₂ d'' cls

  lift-pos (minAcase₀ {eq = eq} c) Γ'' γ⊑ υ_p _
    with lift-syn c Γ'' γ⊑
  ... | ψ₀ , ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ ,
        acase₀ cls (match+ₛ ψ₀ eq) (⇓Sub ⇑□ ~?₁) (⇓Sub ⇑□ ~?₁)

  lift-pos (minAcase₁ {τ₀ = τ₀} {D = D} {eq = eq} {ς₁ = ς₁} {γ₁ = γ₁} c f) Γ'' γ⊑ υ_p υo⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | q⊑ψγ | ψ₀'' , d₀'' , ψ₀''⊑τ₀
    with unmatch+-min-cov τ₀ eq ς₁ ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
              (syn-precision
                 (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑)
                 (⊑.refl {A = Exp}) d₀'' dγ))
           (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq)
  ... | ς₁⊑fst , _
    with lift-pos c ((fst+ₛ' (_ isSlice ψ₀''⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ ς₁⊑fst (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑))
           υ_p υo⊑
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ ,
        acase₁ d₀'' (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq) cls (⇓Sub ⇑□ ~?₁)

  lift-pos (minAcase₂ {τ₀ = τ₀} {D = D} {eq = eq} {ς₂ = ς₂} {γ₂ = γ₂} c f) Γ'' γ⊑ υ_p υo⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | ψγ | dγ | q⊑ψγ | ψ₀'' , d₀'' , ψ₀''⊑τ₀
    with unmatch+-min-cov τ₀ eq ⊥ₛ ς₂
           (⊑.trans {A = Typ} q⊑ψγ
              (syn-precision
                 (⊑.trans {A = Assms} (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                 (⊑.refl {A = Exp}) d₀'' dγ))
           (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq)
  ... | _ , ς₂⊑snd
    with lift-pos c ((snd+ₛ' (_ isSlice ψ₀''⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ ς₂⊑snd (⊑.trans {A = Assms} (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
           υ_p υo⊑
  ... | ϕ , υ⊑ϕ , _ , _ , cls =
        ϕ , υ⊑ϕ , _ , _ ,
        acase₂ d₀'' (match+ₛ (_ isSlice ψ₀''⊑τ₀) eq) (⇓Sub ⇑□ ~?₁) cls

extract : ∀ {n Γ₀ C n_f Γ τ τ_p}
            {Cls : n , Γ₀ ⊢ C at synPos τ_p ▷ n_f , Γ [ ⇐mode τ ]}
            {υ : ⌊ τ ⌋} {κ : ⌊ C ⌋} {γ : ⌊ Γ₀ ⌋}
        → Cls ◂ υ ⤳ κ ⊣ γ → AnaSlice Cls υ
extract {κ = κ} {γ = γ} c =
  let (ψ_p , ϕ , υ⊑ϕ , n' , Γ' , cls) = lift-syn c γ (⊑.refl {A = Assms})
  in record { κ = κ ; γ = γ ; type = ψ_p ; focus = ϕ ; focus⊒ = υ⊑ϕ
            ; valid = n' , Γ' , cls }

extract-pos : ∀ {n Γ₀ C n_f Γ τ τ_p}
                {Cls : n , Γ₀ ⊢ C at anaPos τ_p ▷ n_f , Γ [ ⇐mode τ ]}
                {υ : ⌊ τ ⌋} {κ : ⌊ C ⌋} {υ_outer : ⌊ τ_p ⌋} {γ : ⌊ Γ₀ ⌋}
            → Cls ◂ υ ⤳ κ ⇓ υ_outer ⊣ γ → AnaPosSlice Cls υ
extract-pos {κ = κ} {υ_outer = υ_outer} {γ = γ} c =
  let (ϕ , υ⊑ϕ , n' , Γ' , cls) = lift-pos c γ (⊑.refl {A = Assms}) υ_outer (⊑.refl {A = Typ})
  in record { κ = κ ; γ = γ ; υ_outer = υ_outer ; focus = ϕ ; focus⊒ = υ⊑ϕ
            ; valid = n' , Γ' , cls }

-- Totality: every classification and query has a calculus derivation.
mutual
  ana-slice : ∀ {n Γ₀ C n_f Γ τ τ_p}
            → (Cls : n , Γ₀ ⊢ C at synPos τ_p ▷ n_f , Γ [ ⇐mode τ ])
            → (υ : ⌊ τ ⌋)
            → ∃[ κ ] ∃[ γ ] (Cls ◂ υ ⤳ κ ⊣ γ)

  ana-slice-pos : ∀ {n Γ₀ C n_f Γ τ τ_p}
                → (Cls : n , Γ₀ ⊢ C at anaPos τ_p ▷ n_f , Γ [ ⇐mode τ ])
                → (υ : ⌊ τ ⌋)
                → ∃[ κ ] Σ[ υ_outer ∈ ⌊ τ_p ⌋ ] ∃[ γ ] (Cls ◂ υ ⤳ κ ⇓ υ_outer ⊣ γ)

  ana-slice (sλ: wf Cls') υ
    with ana-slice Cls' υ
  ... | κ , ((_ ∷ _) isSlice ⊑∷ h t) , c = _ , _ , minSλ: c
  ana-slice (s∘₁ Cls' eq d₂) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minS∘₁ c
  ana-slice (s∘₂ D₁ eq Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υo , γ' , cₚ
    = _ , _ , minS∘₂ cₚ (minJointFixedAssmsExists D₁ (unmatch⇒-min eq υo ⊥ₛ))
  ana-slice (s<>₁ Cls' eq wf) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minS<>₁ c
  ana-slice (s&₁ Cls' d₂) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minS&₁ c
  ana-slice (s&₂ d₁ Cls') υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minS&₂ c
  ana-slice (sι₁ Cls') υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSι₁ c
  ana-slice (sι₂ Cls') υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSι₂ c
  ana-slice (scase₀ Cls' eq d₁ d₂ con) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minScase₀ c
  ana-slice (scase₁ D eq Cls' d₂ con) υ
    with ana-slice Cls' υ
  ... | κ , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , minScase₁ c (minJointFixedAssmsExists D (unmatch+-min eq (_ isSlice h) ⊥ₛ))
  ana-slice (scase₂ D eq d₁ Cls' con) υ
    with ana-slice Cls' υ
  ... | κ , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , minScase₂ c (minJointFixedAssmsExists D (unmatch+-min eq ⊥ₛ (_ isSlice h)))
  ana-slice (sπ₁ Cls' eq) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSπ₁ c
  ana-slice (sπ₂ Cls' eq) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSπ₂ c
  ana-slice (sΛ Cls') υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSΛ c
  ana-slice (sdef₁ Cls' d₂) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , minSdef₁ c
  ana-slice (sdef₂ D Cls') υ
    with ana-slice Cls' υ
  ... | κ , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , minSdef₂ c (minJointFixedAssmsExists D (_ isSlice h))

  ana-slice-pos a○ υ = _ , _ , _ , minA○ υ
  ana-slice-pos (aSub Cls' con) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , _ , minASub c
  ana-slice-pos (aλ: con eq wf Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , ((_ ∷ _) isSlice ⊑∷ h t) , c = _ , _ , _ , minAλ: c
  ana-slice-pos (aλ⇒ eq Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , ((_ ∷ _) isSlice ⊑∷ h t) , c = _ , _ , _ , minAλ⇒ c
  ana-slice-pos (a&₁ eq Cls' d₂) υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , γ , c = _ , _ , _ , minA&₁ c
  ana-slice-pos (a&₂ eq d₁ Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , γ , c = _ , _ , _ , minA&₂ c
  ana-slice-pos (aι₁ eq Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , γ , c = _ , _ , _ , minAι₁ c
  ana-slice-pos (aι₂ eq Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , γ , c = _ , _ , _ , minAι₂ c
  ana-slice-pos (acase₀ Cls' eq d₁ d₂) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , _ , minAcase₀ c
  ana-slice-pos (acase₁ D eq Cls' d₂) υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , _ , minAcase₁ c (minJointFixedAssmsExists D (unmatch+-min eq (_ isSlice h) ⊥ₛ))
  ana-slice-pos (acase₂ D eq d₁ Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , _ , minAcase₂ c (minJointFixedAssmsExists D (unmatch+-min eq ⊥ₛ (_ isSlice h)))
  ana-slice-pos (adef₁ Cls' d₂) υ
    with ana-slice Cls' υ
  ... | κ , γ , c = _ , _ , _ , minAdef₁ c
  ana-slice-pos (adef₂ D Cls') υ
    with ana-slice-pos Cls' υ
  ... | κ , υ_b , ((_ ∷ _) isSlice ⊑∷ h t) , c
    = _ , _ , _ , minAdef₂ c (minJointFixedAssmsExists D (_ isSlice h))
