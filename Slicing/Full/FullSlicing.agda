open import Data.Nat using (ℕ; zero)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax) renaming (_×_ to _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Core
open import Core.Typ.Lift using
  (match⇒ₛ; dom⇒ₛ; cod⇒ₛ; match×ₛ; fst×ₛ'; snd×ₛ;
   match+ₛ; fst+ₛ'; snd+ₛ'; match∀ₛ; body∀ₛ;
   unmatch⇒-min-cov; unmatch×-min-cov; unmatch+-min-cov;
   unmatch⇒-min-least; unmatch×-min-least; unmatch+-min-least;
   unmatch⇒-min-□; unmatch×-min-□; unmatch+-min-□;
   ann-⇒-plain)
open import Core.Typ.Properties using
  (sub-⊑; ⊔-⇒-⊑; ⊔-×-⊑; ⊔-+-⊑; ⊔-mono-⊑; ⊔-ann-⇒-⊑)
open import Core.Typ.Precision using (~-⊑-down)
open import Core.Typ.WellFormedness using (wf□; wf-⊑)
open import Core.Typ.Consistency using (~?₁; ~?₂)
open import Core.Assms.Precision using (shiftΓ-⊑; unshiftΓ-⊑)
open import Semantics.Statics
open import Semantics.Graduality using
  (mode-⊑; ⇒mode-⊑; static-gradual-syn; syn-precision)
open import Slicing.Synthesis.Synthesis using (SynSlice_◂_; IsMinimal)
import Slicing.Synthesis.Synthesis as SS
open import Slicing.Synthesis.FixedAssmsSynthesis using
  (FixedAssmsSynSlice; static-gradual-syn-exp; MinJointFixedAssmsSynSlice;
   joint-σ; joint-γ; joint-ψ; joint-syn; joint-valid; joint-synslice;
   joint-σ-fixed-≡; fixed; fixed-min; joint; joint-min)
open import Slicing.Analysis.AnaSlicing using
  (ana-cls-to-syn; syn-cls-precision)
open import Slicing.Full.Full
open import Slicing.Full.FullSliceCalc

-- Soundness of the full-slice calculation judgment.
module Slicing.Full.FullSlicing where

private
  ⇒-inj-fst : ∀ {a b c d : Typ} → a ⇒ b ≡ c ⇒ d → a ≡ c
  ⇒-inj-fst refl = refl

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

  ⊑□-inv : ∀ {x : Typ} → x ⊑t □ → x ≡ □
  ⊑□-inv ⊑□ = refl

mutual
  focus : ∀ {n Γ₀ C n_f Γ e τ τₚ}
            {Cls : n , Γ₀ ⊢ C at synPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
            {D : n_f , Γ ⊢ e ⇑ τ}
            {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋} {γ : ⌊ Γ₀ ⌋}
        → Cls , D ◂ u ⤳ κ ∣ σ ⊣ γ
        → SynSlice D ◂ u

  focus (minS○ f) = joint-synslice f
  focus (minSι₁ c) = focus c
  focus (minSι₂ c) = focus c
  focus (minS&₁ c) = focus c
  focus (minS&₂ c) = focus c
  focus (minSπ₁ c) = focus c
  focus (minSπ₂ c) = focus c
  focus (minS∘₁ c) = focus c
  focus (minS<>₁ c) = focus c
  focus (minS∘₂ c f) = focus-pos c
  focus (minSλ: c) = focus c
  focus (minSΛ c) = focus c
  focus (minSdef₁ c) = focus c
  focus (minSdef₂ c f) = focus c
  focus (minScase₀ c) = focus c
  focus (minScase₁ c f) = focus c
  focus (minScase₂ c f) = focus c

  focus-pos : ∀ {n Γ₀ C n_f Γ e τ τₚ}
                {Cls : n , Γ₀ ⊢ C at anaPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
                {D : n_f , Γ ⊢ e ⇑ τ}
                {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋}
                {uₒ : ⌊ τₚ ⌋} {γ : ⌊ Γ₀ ⌋}
            → Cls , D ◂ u ⤳ κ ∣ σ ⇓ uₒ ⊣ γ
            → SynSlice D ◂ u

  focus-pos (minASub c) = focus c
  focus-pos (minAι₁ c) = focus-pos c
  focus-pos (minAι₂ c) = focus-pos c
  focus-pos (minA&₁ c) = focus-pos c
  focus-pos (minA&₂ c) = focus-pos c
  focus-pos (minAλ⇒ c) = focus-pos c
  focus-pos (minAλ: c) = focus-pos c
  focus-pos (minAdef₁ c) = focus c
  focus-pos (minAdef₂ c f) = focus-pos c
  focus-pos (minAcase₀ c) = focus c
  focus-pos (minAcase₁ c f) = focus-pos c
  focus-pos (minAcase₂ c f) = focus-pos c

mutual
  focus-σ : ∀ {n Γ₀ C n_f Γ e τ τₚ}
              {Cls : n , Γ₀ ⊢ C at synPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
              {D : n_f , Γ ⊢ e ⇑ τ}
              {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋} {γ : ⌊ Γ₀ ⌋}
          → (c : Cls , D ◂ u ⤳ κ ∣ σ ⊣ γ)
          → SS._↓σ (focus c) ≡ σ .↓
  focus-σ (minS○ f) = refl
  focus-σ (minSι₁ c) = focus-σ c
  focus-σ (minSι₂ c) = focus-σ c
  focus-σ (minS&₁ c) = focus-σ c
  focus-σ (minS&₂ c) = focus-σ c
  focus-σ (minSπ₁ c) = focus-σ c
  focus-σ (minSπ₂ c) = focus-σ c
  focus-σ (minS∘₁ c) = focus-σ c
  focus-σ (minS<>₁ c) = focus-σ c
  focus-σ (minS∘₂ c f) = focus-pos-σ c
  focus-σ (minSλ: c) = focus-σ c
  focus-σ (minSΛ c) = focus-σ c
  focus-σ (minSdef₁ c) = focus-σ c
  focus-σ (minSdef₂ c f) = focus-σ c
  focus-σ (minScase₀ c) = focus-σ c
  focus-σ (minScase₁ c f) = focus-σ c
  focus-σ (minScase₂ c f) = focus-σ c

  focus-pos-σ : ∀ {n Γ₀ C n_f Γ e τ τₚ}
                  {Cls : n , Γ₀ ⊢ C at anaPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
                  {D : n_f , Γ ⊢ e ⇑ τ}
                  {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋}
                  {uₒ : ⌊ τₚ ⌋} {γ : ⌊ Γ₀ ⌋}
              → (c : Cls , D ◂ u ⤳ κ ∣ σ ⇓ uₒ ⊣ γ)
              → SS._↓σ (focus-pos c) ≡ σ .↓
  focus-pos-σ (minASub c) = focus-σ c
  focus-pos-σ (minAι₁ c) = focus-pos-σ c
  focus-pos-σ (minAι₂ c) = focus-pos-σ c
  focus-pos-σ (minA&₁ c) = focus-pos-σ c
  focus-pos-σ (minA&₂ c) = focus-pos-σ c
  focus-pos-σ (minAλ⇒ c) = focus-pos-σ c
  focus-pos-σ (minAλ: c) = focus-pos-σ c
  focus-pos-σ (minAdef₁ c) = focus-σ c
  focus-pos-σ (minAdef₂ c f) = focus-pos-σ c
  focus-pos-σ (minAcase₀ c) = focus-σ c
  focus-pos-σ (minAcase₁ c f) = focus-pos-σ c
  focus-pos-σ (minAcase₂ c f) = focus-pos-σ c

-- A calculation can be replayed under any assumptions above its calculated
-- external assumptions.  At an analysis position it can likewise be replayed
-- at any outer demand above the one it calculated.  These bounded lifts keep
-- the focused SynSlice fixed while rebuilding the context-powered typing.
mutual
  lift-syn : ∀ {n Γ₀ C n_f Γ e τ τₚ}
               {Cls : n , Γ₀ ⊢ C at synPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
               {D : n_f , Γ ⊢ e ⇑ τ}
               {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋} {γ : ⌊ Γ₀ ⌋}
           → (c : Cls , D ◂ u ⤳ κ ∣ σ ⊣ γ)
           → (Γ'' : ⌊ Γ₀ ⌋) → γ ⊑ₛ Γ''
           → Σ[ ψₚ ∈ ⌊ τₚ ⌋ ] Σ[ n'' ∈ ℕ ]
             Σ[ Γᶠ ∈ ⌊ Γ ⌋ ] Σ[ φᶠ ∈ ⌊ τ ⌋ ]
               (SS._↓γₛ (focus c) ⊑ₛ Γᶠ) ∧
               (n , Γ'' .↓ ⊢ κ .↓ at synPos (ψₚ .↓) ▷ n'' , Γᶠ .↓
                  [ ⇒mode (φᶠ .↓) ]) ∧
               (n'' , Γᶠ .↓ ⊢ SS._↓σ (focus c) ⇑ φᶠ .↓)

  lift-pos : ∀ {n Γ₀ C n_f Γ e τ τₚ}
               {Cls : n , Γ₀ ⊢ C at anaPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
               {D : n_f , Γ ⊢ e ⇑ τ}
               {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋}
               {uₒ : ⌊ τₚ ⌋} {γ : ⌊ Γ₀ ⌋}
           → (c : Cls , D ◂ u ⤳ κ ∣ σ ⇓ uₒ ⊣ γ)
           → (Γ'' : ⌊ Γ₀ ⌋) → γ ⊑ₛ Γ''
           → (uₚ : ⌊ τₚ ⌋) → uₒ ⊑ₛ uₚ
           → Σ[ n'' ∈ ℕ ] Σ[ Γᶠ ∈ ⌊ Γ ⌋ ] Σ[ φᶠ ∈ ⌊ τ ⌋ ]
               (SS._↓γₛ (focus-pos c) ⊑ₛ Γᶠ) ∧
               (n , Γ'' .↓ ⊢ κ .↓ at anaPos (uₚ .↓) ▷ n'' , Γᶠ .↓
                  [ ⇒mode (φᶠ .↓) ]) ∧
               (n'' , Γᶠ .↓ ⊢ SS._↓σ (focus-pos c) ⇑ φᶠ .↓)

  lift-syn (minS○ {D = D} f) Γ'' γ⊑
    with static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D
  ... | φ' , d' , φ'⊑ =
    ↑ φ'⊑ , _ , Γ'' , ↑ φ'⊑ , γ⊑ , s○ , d'

  lift-syn (minSι₁ c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ψₚ +ₛ ⊥ₛ , n' , Γᶠ , φᶠ , focus⊑ , sι₁ cls , d

  lift-syn (minSι₂ c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ⊥ₛ +ₛ ψₚ , n' , Γᶠ , φᶠ , focus⊑ , sι₂ cls , d

  lift-syn (minS&₁ c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ψₚ ×ₛ ⊥ₛ , n' , Γᶠ , φᶠ , focus⊑ , s&₁ cls ⇑□ , d

  lift-syn (minS&₂ c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ⊥ₛ ×ₛ ψₚ , n' , Γᶠ , φᶠ , focus⊑ , s&₂ ⇑□ cls , d

  lift-syn (minSπ₁ {eq = eq} c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    fst×ₛ' ψₚ eq , n' , Γᶠ , φᶠ , focus⊑ ,
    sπ₁ cls (match×ₛ ψₚ eq) , d

  lift-syn (minSπ₂ {eq = eq} c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    snd×ₛ ψₚ eq , n' , Γᶠ , φᶠ , focus⊑ ,
    sπ₂ cls (match×ₛ ψₚ eq) , d

  lift-syn (minS∘₁ {eq = eq} c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    cod⇒ₛ ψₚ eq , n' , Γᶠ , φᶠ , focus⊑ ,
    s∘₁ cls (match⇒ₛ ψₚ eq) (⇓Sub ⇑□ ~?₁) , d

  lift-syn (minS<>₁ {eq = eq} c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ↑ (sub-⊑ zero ⊑□ (body∀ₛ ψₚ eq .proof)) ,
    n' , Γᶠ , φᶠ , focus⊑ , s<>₁ cls (match∀ₛ ψₚ eq) wf□ , d

  lift-syn (minSλ: {wf = wf} {φ₁ = φ₁} c) Γ'' γ⊑
    with lift-syn c (φ₁ ∷ₛ Γ'') (⊑∷ (⊑.refl {A = Typ}) γ⊑)
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    φ₁ ⇒ₛ ψₚ , n' , Γᶠ , φᶠ , focus⊑ ,
    sλ: (wf-⊑ wf (φ₁ .proof)) cls , d

  lift-syn
      (minS∘₂ {τ₀ = τ₀} {D₁ = D₁} {eq = eq} {uₒ = uₒ}
               {γ' = γ'} c f)
      Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₁
  ... | ψγ | dγ | q⊑ψγ | ψ' , d' , ψ'⊑τ₀
    with unmatch⇒-min-cov τ₀ eq uₒ ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
             (syn-precision
               (⊑.trans {A = Assms}
                 (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ') γ⊑)
               (⊑.refl {A = Exp}) d' dγ))
           (match⇒ₛ (_ isSlice ψ'⊑τ₀) eq)
  ... | uₒ⊑dom , _
    with lift-pos c Γ''
           (⊑.trans {A = Assms}
             (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ') γ⊑)
           (dom⇒ₛ (_ isSlice ψ'⊑τ₀) eq) uₒ⊑dom
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    cod⇒ₛ (_ isSlice ψ'⊑τ₀) eq , n' , Γᶠ , φᶠ , focus⊑ ,
    s∘₂ d' (match⇒ₛ (_ isSlice ψ'⊑τ₀) eq) cls , d

  lift-syn (minSΛ {γ' = γ'} c) Γ'' γ⊑
    with lift-syn c (shiftΓₛ Γ'')
           (⊑.trans {A = Assms}
             (⊑.reflexive {A = Assms}
               (sym (shift-unshiftΓ (γ' .↓) (γ' .proof))))
             (shiftΓ-⊑ γ⊑))
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ∀·ₛ ψₚ , n' , Γᶠ , φᶠ , focus⊑ , sΛ cls , d

  lift-syn (minSdef₁ c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ⊥ₛ , n' , Γᶠ , φᶠ , focus⊑ , sdef₁ cls ⇑□ , d

  lift-syn
      (minSdef₂ {τ' = τ'} {D₁ = D₁} {φ = φ} {γ₂ = γ₂} c f)
      Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₁
  ... | ψγ | dγ | φ⊑ψγ | ψ' , d' , ψ'⊑τ'
    with lift-syn c ((_ isSlice ψ'⊑τ') ∷ₛ Γ'')
           (⊑∷
             (⊑.trans {A = Typ} φ⊑ψγ
               (syn-precision
                 (⊑.trans {A = Assms}
                   (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                 (⊑.refl {A = Exp}) d' dγ))
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ψₚ , n' , Γᶠ , φᶠ , focus⊑ , sdef₂ d' cls , d

  lift-syn (minScase₀ {eq = eq} c) Γ'' γ⊑ with lift-syn c Γ'' γ⊑
  ... | ψ₀ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ⊥ₛ , n' , Γᶠ , φᶠ , focus⊑ ,
    scase₀ cls (match+ₛ ψ₀ eq) ⇑□ ⇑□ ~?₁ , d

  lift-syn
      (minScase₁ {τ₀ = τ₀} {D₀ = D₀} {eq = eq} {con = con}
                  {φ₁ = φ₁} {γ₁ = γ₁} c f)
      Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₀
  ... | ψγ | dγ | q⊑ψγ | ψ₀' , d₀' , ψ₀'⊑τ₀
    with unmatch+-min-cov τ₀ eq φ₁ ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
             (syn-precision
               (⊑.trans {A = Assms}
                 (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑)
               (⊑.refl {A = Exp}) d₀' dγ))
           (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq)
  ... | φ₁⊑fst , _
    with lift-syn c ((fst+ₛ' (_ isSlice ψ₀'⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ φ₁⊑fst
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑))
  ... | ψ₁' , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ↑ (⊔-mono-⊑ con (ψ₁' .proof) ⊑□) ,
    n' , Γᶠ , φᶠ , focus⊑ ,
    scase₁ d₀' (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq) cls ⇑□ ~?₁ , d

  lift-syn
      (minScase₂ {τ₀ = τ₀} {D₀ = D₀} {eq = eq} {con = con}
                  {φ₂ = φ₂} {γ₂ = γ₂} c f)
      Γ'' γ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₀
  ... | ψγ | dγ | q⊑ψγ | ψ₀' , d₀' , ψ₀'⊑τ₀
    with unmatch+-min-cov τ₀ eq ⊥ₛ φ₂
           (⊑.trans {A = Typ} q⊑ψγ
             (syn-precision
               (⊑.trans {A = Assms}
                 (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
               (⊑.refl {A = Exp}) d₀' dγ))
           (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq)
  ... | _ , φ₂⊑snd
    with lift-syn c ((snd+ₛ' (_ isSlice ψ₀'⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ φ₂⊑snd
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
  ... | ψ₂' , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    ↑ (⊔-mono-⊑ con ⊑□ (ψ₂' .proof)) ,
    n' , Γᶠ , φᶠ , focus⊑ ,
    scase₂ d₀' (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq) ⇑□ cls ~?₂ , d

  lift-pos (minASub {con = con} c) Γ'' γ⊑ uₚ _
    with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    aSub cls (~-⊑-down con (uₚ .proof) (ψₚ .proof)) , d

  lift-pos (minAι₁ {τₒ = τₒ} {eq = eq} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with unmatch+-min-cov τₒ eq uᵢ ⊥ₛ uₒ⊑ (match+ₛ uₚ eq)
  ... | uᵢ⊑fst , _
    with lift-pos c Γ'' γ⊑ (fst+ₛ' uₚ eq) uᵢ⊑fst
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ , aι₁ (match+ₛ uₚ eq) cls , d

  lift-pos (minAι₂ {τₒ = τₒ} {eq = eq} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with unmatch+-min-cov τₒ eq ⊥ₛ uᵢ uₒ⊑ (match+ₛ uₚ eq)
  ... | _ , uᵢ⊑snd
    with lift-pos c Γ'' γ⊑ (snd+ₛ' uₚ eq) uᵢ⊑snd
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ , aι₂ (match+ₛ uₚ eq) cls , d

  lift-pos (minA&₁ {τₒ = τₒ} {eq = eq} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with unmatch×-min-cov τₒ eq uᵢ ⊥ₛ uₒ⊑ (match×ₛ uₚ eq)
  ... | uᵢ⊑fst , _
    with lift-pos c Γ'' γ⊑ (fst×ₛ' uₚ eq) uᵢ⊑fst
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    a&₁ (match×ₛ uₚ eq) cls (⇓Sub ⇑□ ~?₁) , d

  lift-pos (minA&₂ {τₒ = τₒ} {eq = eq} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with unmatch×-min-cov τₒ eq ⊥ₛ uᵢ uₒ⊑ (match×ₛ uₚ eq)
  ... | _ , uᵢ⊑snd
    with lift-pos c Γ'' γ⊑ (snd×ₛ uₚ eq) uᵢ⊑snd
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    a&₂ (match×ₛ uₚ eq) (⇓Sub ⇑□ ~?₁) cls , d

  lift-pos (minAλ⇒ {τₒ = τₒ} {eq = eq} {φ₁ = φ₁} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with unmatch⇒-min-cov τₒ eq φ₁ uᵢ uₒ⊑ (match⇒ₛ uₚ eq)
  ... | φ₁⊑dom , uᵢ⊑cod
    with lift-pos c ((dom⇒ₛ uₚ eq) ∷ₛ Γ'') (⊑∷ φ₁⊑dom γ⊑)
           (cod⇒ₛ uₚ eq) uᵢ⊑cod
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ , aλ⇒ (match⇒ₛ uₚ eq) cls , d

  lift-pos
      (minAλ: {τₒ = τₒ} {τ₁ = τ₁} {con = con} {eq = eq} {wf = wf}
               {φ₁ = φ₁} {uᵢ = uᵢ} c)
      Γ'' γ⊑ uₚ uₒ⊑
    with ⊔-ann-⇒-⊑ (uₚ .proof) (φ₁ .proof) eq
  ... | _ , bₚ , eqₚ , bₚ⊑τ₂
    with unmatch⇒-min-cov τₒ (proj₂ (ann-⇒-plain {τₒ} {τ₁} eq))
           ⊥ₛ uᵢ uₒ⊑
           (proj₂ (ann-⇒-plain {uₚ .↓} {φ₁ .↓} eqₚ))
  ... | _ , uᵢ⊑bₚ
    with lift-pos c (φ₁ ∷ₛ Γ'') (⊑∷ (⊑.refl {A = Typ}) γ⊑)
           (_ isSlice bₚ⊑τ₂) uᵢ⊑bₚ
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    aλ: (~-⊑-down con (uₚ .proof) (⊑⇒ (φ₁ .proof) ⊑□))
      eqₚ (wf-⊑ wf (φ₁ .proof)) cls , d

  lift-pos (minAdef₁ c) Γ'' γ⊑ uₚ _ with lift-syn c Γ'' γ⊑
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ , adef₁ cls (⇓Sub ⇑□ ~?₁) , d

  lift-pos
      (minAdef₂ {τ' = τ'} {D₁ = D₁} {φ = φ} {γ₂ = γ₂} c f)
      Γ'' γ⊑ uₚ uₒ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₁
  ... | ψγ | dγ | φ⊑ψγ | ψ' , d' , ψ'⊑τ'
    with lift-pos c ((_ isSlice ψ'⊑τ') ∷ₛ Γ'')
           (⊑∷
             (⊑.trans {A = Typ} φ⊑ψγ
               (syn-precision
                 (⊑.trans {A = Assms}
                   (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
                 (⊑.refl {A = Exp}) d' dγ))
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
           uₚ uₒ⊑
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ , adef₂ d' cls , d

  lift-pos (minAcase₀ {eq = eq} c) Γ'' γ⊑ uₚ _ with lift-syn c Γ'' γ⊑
  ... | ψ₀ , n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    acase₀ cls (match+ₛ ψ₀ eq) (⇓Sub ⇑□ ~?₁) (⇓Sub ⇑□ ~?₁) , d

  lift-pos
      (minAcase₁ {τ₀ = τ₀} {D₀ = D₀} {eq = eq} {φ₁ = φ₁}
                  {γ₁ = γ₁} c f)
      Γ'' γ⊑ uₚ uₒ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₀
  ... | ψγ | dγ | q⊑ψγ | ψ₀' , d₀' , ψ₀'⊑τ₀
    with unmatch+-min-cov τ₀ eq φ₁ ⊥ₛ
           (⊑.trans {A = Typ} q⊑ψγ
             (syn-precision
               (⊑.trans {A = Assms}
                 (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑)
               (⊑.refl {A = Exp}) d₀' dγ))
           (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq)
  ... | φ₁⊑fst , _
    with lift-pos c ((fst+ₛ' (_ isSlice ψ₀'⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ φ₁⊑fst
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₁) γ⊑))
           uₚ uₒ⊑
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    acase₁ d₀' (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq) cls (⇓Sub ⇑□ ~?₁) , d

  lift-pos
      (minAcase₂ {τ₀ = τ₀} {D₀ = D₀} {eq = eq} {φ₂ = φ₂}
                  {γ₂ = γ₂} c f)
      Γ'' γ⊑ uₚ uₒ⊑
    with joint-ψ f | joint-syn f | joint-valid f
       | static-gradual-syn (Γ'' .proof) ((joint-σ f) .proof) D₀
  ... | ψγ | dγ | q⊑ψγ | ψ₀' , d₀' , ψ₀'⊑τ₀
    with unmatch+-min-cov τ₀ eq ⊥ₛ φ₂
           (⊑.trans {A = Typ} q⊑ψγ
             (syn-precision
               (⊑.trans {A = Assms}
                 (⊑ₛLat.x⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑)
               (⊑.refl {A = Exp}) d₀' dγ))
           (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq)
  ... | _ , φ₂⊑snd
    with lift-pos c ((snd+ₛ' (_ isSlice ψ₀'⊑τ₀) eq) ∷ₛ Γ'')
           (⊑∷ φ₂⊑snd
             (⊑.trans {A = Assms}
               (⊑ₛLat.y⊑ₛx⊔ₛy {A = Assms} (joint-γ f) γ₂) γ⊑))
           uₚ uₒ⊑
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d =
    n' , Γᶠ , φᶠ , focus⊑ ,
    acase₂ d₀' (match+ₛ (_ isSlice ψ₀'⊑τ₀) eq) (⇓Sub ⇑□ ~?₁) cls , d

mutual
  extract : ∀ {n Γ₀ C n_f Γ e τ τₚ}
              {Cls : n , Γ₀ ⊢ C at synPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
              {D : n_f , Γ ⊢ e ⇑ τ}
              {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋} {γ : ⌊ Γ₀ ⌋}
          → (c : Cls , D ◂ u ⤳ κ ∣ σ ⊣ γ)
          → SynTypeSlice Cls D u
  extract {κ = κ} {γ = γ} c with lift-syn c γ (⊑.refl {A = Assms})
  ... | ψₚ , n' , Γᶠ , φᶠ , focus⊑ , cls , d = record
    { κ = κ ; γ = γ ; outer = ψₚ ; focus-slice = focus c
    ; powered = n' , Γᶠ , φᶠ , focus⊑ , cls , d }

  extract-pos : ∀ {n Γ₀ C n_f Γ e τ τₚ}
                  {Cls : n , Γ₀ ⊢ C at anaPos τₚ ▷ n_f , Γ [ ⇒mode τ ]}
                  {D : n_f , Γ ⊢ e ⇑ τ}
                  {u : ⌊ τ ⌋} {κ : ⌊ C ⌋} {σ : ⌊ e ⌋}
                  {uₒ : ⌊ τₚ ⌋} {γ : ⌊ Γ₀ ⌋}
              → (c : Cls , D ◂ u ⤳ κ ∣ σ ⇓ uₒ ⊣ γ)
              → SynPosTypeSlice Cls D u
  extract-pos {κ = κ} {uₒ = uₒ} {γ = γ} c
    with lift-pos c γ (⊑.refl {A = Assms}) uₒ (⊑.refl {A = Typ})
  ... | n' , Γᶠ , φᶠ , focus⊑ , cls , d = record
    { pos-κ = κ ; pos-γ = γ ; pos-outer = uₒ
    ; pos-focus-slice = focus-pos c
    ; pos-powered = n' , Γᶠ , φᶠ , focus⊑ , cls , d }
