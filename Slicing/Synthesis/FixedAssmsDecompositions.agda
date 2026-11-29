open import Data.Nat hiding (_+_; _⊔_)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax; ∃-syntax) renaming (_×_ to _∧_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_; refl; subst; cong)
open import Data.Empty using (⊥-elim)
open import Data.List using (_∷_)
open import Core
open import Semantics.Statics
open import Semantics.Graduality using (static-gradual-syn; syn-precision)
open import Slicing.Synthesis.Synthesis using (IsMinimal)
open import Slicing.Synthesis.FixedAssmsSynthesis

-- Decomposition lemmas for minimal term-minimal (fixed-assumption) synthesis slices, the
-- analogues of Slicing.Synthesis.Decompositions over the case-free fragment sliced by
-- Slicing.Synthesis.FixedAssmsSlicing.
-- Dissertation: §5.5 Decompositions, §8.3 Term-Minimality, §8.5 Calculating Term-Minimal Slices.
-- POPL: §4.5 Decompositions, §8.2 Term-Minimal Slices, §8.3 Calculating Term-Minimal Slices.
module Slicing.Synthesis.FixedAssmsDecompositions where

open ⊑ {A = Typ} using () renaming (refl to ⊑t-refl; trans to ⊑t-trans)
open ⊑ {A = Exp} using () renaming (refl to ⊑e-refl)
open ⊑ {A = Assms} using () renaming (refl to ⊑a-refl)

↾ψ : ∀ {n Γ e τ} → (D : n , Γ ⊢ e ⇑ τ) → (γ : ⌊ Γ ⌋) → ⌊ τ ⌋
↾ψ D γ = ↑ (proj₂ (proj₂ (static-gradual-syn (γ .proof) ⊑e-refl D)))

↾D : ∀ {n Γ e τ} → (D : n , Γ ⊢ e ⇑ τ) → (γ : ⌊ Γ ⌋)
   → n , γ .↓ ⊢ e ⇑ (↾ψ D γ) .↓
↾D D γ = proj₁ (proj₂ (static-gradual-syn (γ .proof) ⊑e-refl D))

&-injₗ : ∀ {a b c d : Exp} → a & b ≡ c & d → a ≡ c
&-injₗ refl = refl

&-injᵣ : ∀ {a b c d : Exp} → a & b ≡ c & d → b ≡ d
&-injᵣ refl = refl

π₁-inj : ∀ {a b : Exp} → π₁ a ≡ π₁ b → a ≡ b
π₁-inj refl = refl

π₂-inj : ∀ {a b : Exp} → π₂ a ≡ π₂ b → a ≡ b
π₂-inj refl = refl

Λ-inj : ∀ {a b : Exp} → Λ a ≡ Λ b → a ≡ b
Λ-inj refl = refl

ι₁-inj : ∀ {a b : Exp} → ι₁ a ≡ ι₁ b → a ≡ b
ι₁-inj refl = refl

ι₂-inj : ∀ {a b : Exp} → ι₂ a ≡ ι₂ b → a ≡ b
ι₂-inj refl = refl

∘-injₗ : ∀ {a b c d : Exp} → a ∘ b ≡ c ∘ d → a ≡ c
∘-injₗ refl = refl

∘-injᵣ : ∀ {a b c d : Exp} → a ∘ b ≡ c ∘ d → b ≡ d
∘-injᵣ refl = refl

<>-injₗ : ∀ {a b : Exp} {σ σ' : Typ} → a < σ > ≡ b < σ' > → a ≡ b
<>-injₗ refl = refl

λ:-injᵣ : ∀ {a b : Exp} {σ σ' : Typ} → λ: σ ⇒ a ≡ λ: σ' ⇒ b → a ≡ b
λ:-injᵣ refl = refl

def-injₗ : ∀ {a b c d : Exp} → def a ⊢ b ≡ def c ⊢ d → a ≡ c
def-injₗ refl = refl

def-injᵣ : ∀ {a b c d : Exp} → def a ⊢ b ≡ def c ⊢ d → b ≡ d
def-injᵣ refl = refl

infixl 6 _&tm_
_&tm_ : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁} {D₂ : n , Γ ⊢ e₂ ⇑ τ₂} {υ₁ υ₂}
      → FixedAssmsSynSlice D₁ υ₁ → FixedAssmsSynSlice D₂ υ₂
      → FixedAssmsSynSlice (⇑& D₁ D₂) (υ₁ ×ₛ υ₂)
(σ₁ ⇑ ϕ₁ ∈ d₁ ⊒ v₁) &tm (σ₂ ⇑ ϕ₂ ∈ d₂ ⊒ v₂)
  = (σ₁ &ₛ σ₂) ⇑ (ϕ₁ ×ₛ ϕ₂) ∈ ⇑& d₁ d₂ ⊒ ⊑× v₁ v₂

tmin-prod-decomposability
  : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁} {D₂ : n , Γ ⊢ e₂ ⇑ τ₂}
      {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
      ((m× , _) : MinFixedAssmsSynSlice (⇑& D₁ D₂) (υ₁ ×ₛ υ₂))
    → Σ[ (m₁ , _) ∈ MinFixedAssmsSynSlice D₁ υ₁ ]
      Σ[ (m₂ , _) ∈ MinFixedAssmsSynSlice D₂ υ₂ ]
        m× ≈ m₁ &tm m₂
tmin-prod-decomposability (m× , min)
  with m× .valid | m× ↓σ | m× ↓σ⊑ | m× ↓ϕ⊑ | m× .syn
...  | ⊑× v₁ v₂ | σ₁ & σ₂ | ⊑& σ₁⊑ σ₂⊑ | ⊑× ϕ₁⊑ ϕ₂⊑ | ⇑& d₁ d₂
  = (s₁ , min₁) , (s₂ , min₂) , refl
  where
    s₁ = (σ₁ isSlice σ₁⊑) ⇑ ↑ ϕ₁⊑ ∈ d₁ ⊒ v₁
    s₂ = (σ₂ isSlice σ₂⊑) ⇑ ↑ ϕ₂⊑ ∈ d₂ ⊒ v₂
    min₁ : IsMinimal s₁
    min₁ t t⊑s₁ = &-injₗ (min (t &tm s₂) (⊑& t⊑s₁ ⊑e-refl))
    min₂ : IsMinimal s₂
    min₂ t t⊑s₂ = &-injᵣ (min (s₁ &tm t) (⊑& ⊑e-refl t⊑s₂))


π₁tm : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
     → FixedAssmsSynSlice D (υ₁ ×ₛ υ₂)
     → FixedAssmsSynSlice (⇑π₁ {τ₂ = τ₂} D ⊔□×□) υ₁
π₁tm s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑× v₁ _ | ⊑× {τ₁ = ϕ₁} {τ₂ = ϕ₂} ϕ₁⊑τ₁ _ | d
  = π₁ₛ (s ↓σₛ) ⇑ ↑ ϕ₁⊑τ₁ ∈ ⇑π₁ d (⊔□×□ {ϕ₁} {ϕ₂}) ⊒ v₁

π₁tm-↓σ : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
          (s : FixedAssmsSynSlice D (υ₁ ×ₛ υ₂))
        → (π₁tm s) ↓σ ≡ π₁ (s ↓σ)
π₁tm-↓σ s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑× _ _ | ⊑× _ _ | _ = refl

tmin-π₁-decomposability
  : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ : ⌊ τ₁ ⌋}
    → υ .↓ ≢ □
    → ((mπ₁ , _) : MinFixedAssmsSynSlice (⇑π₁ D ⊔□×□) υ)
    → Σ[ (m× , _) ∈ MinFixedAssmsSynSlice D (υ ×ₛ ⊥ₛ) ]
        mπ₁ ≈ π₁tm m×
tmin-π₁-decomposability {D = D} υ≢□ (mπ₁ , min)
  with mπ₁ ↓σ | mπ₁ ↓σ⊑ | mπ₁ .syn | mπ₁ .valid | mπ₁ .type
... | □ | ⊑□ | ⇑□ | ⊑□ | _ = ⊥-elim (υ≢□ refl)
... | π₁ σ' | ⊑π₁ σ'⊑e | ⇑π₁ d x | υ⊑ϕ₁ | ϕ₁ isSlice ϕ₁⊑τ₁
  with syn-precision ⊑a-refl σ'⊑e D d
... | ⊑× {τ₁ = ϕ₁'} {τ₂ = ϕ₂'} ϕ₁'⊑τ₁ ϕ₂'⊑τ₂
  rewrite ⊔t-zeroᵣ {ϕ₁'} | ⊔t-zeroᵣ {ϕ₂'} with refl ← x
  = (s× , min×) , Eq.sym (π₁tm-↓σ s×)
  where
    s× = (σ' isSlice σ'⊑e) ⇑ (↑ ϕ₁'⊑τ₁) ×ₛ (↑ ϕ₂'⊑τ₂) ∈ d ⊒ ⊑× υ⊑ϕ₁ ⊑□
    min× : IsMinimal s×
    min× t t⊑s× = π₁-inj (Eq.trans (min (π₁tm t) p) (π₁tm-↓σ t))
      where
        p : _⊑_ ((π₁tm t) ↓σ) (π₁ σ')
        p rewrite π₁tm-↓σ t = ⊑π₁ t⊑s×
... | ⊑□ rewrite ⊔t-zeroₗ {□ × □} with refl ← x with ⊑□ ← υ⊑ϕ₁ = ⊥-elim (υ≢□ refl)

π₂tm : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
     → FixedAssmsSynSlice D (υ₁ ×ₛ υ₂)
     → FixedAssmsSynSlice (⇑π₂ {τ₁ = τ₁} D ⊔□×□) υ₂
π₂tm s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑× _ v₂ | ⊑× {τ₁ = ϕ₁} {τ₂ = ϕ₂} _ ϕ₂⊑τ₂ | d
  = π₂ₛ (s ↓σₛ) ⇑ ↑ ϕ₂⊑τ₂ ∈ ⇑π₂ d (⊔□×□ {ϕ₁} {ϕ₂}) ⊒ v₂

π₂tm-↓σ : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
          (s : FixedAssmsSynSlice D (υ₁ ×ₛ υ₂))
        → (π₂tm s) ↓σ ≡ π₂ (s ↓σ)
π₂tm-↓σ s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑× _ _ | ⊑× _ _ | _ = refl

tmin-π₂-decomposability
  : ∀ {n Γ e τ₁ τ₂} {D : n , Γ ⊢ e ⇑ τ₁ × τ₂} {υ : ⌊ τ₂ ⌋}
    → υ .↓ ≢ □
    → ((mπ₂ , _) : MinFixedAssmsSynSlice (⇑π₂ D ⊔□×□) υ)
    → Σ[ (m× , _) ∈ MinFixedAssmsSynSlice D (⊥ₛ ×ₛ υ) ]
        mπ₂ ≈ π₂tm m×
tmin-π₂-decomposability {D = D} υ≢□ (mπ₂ , min)
  with mπ₂ ↓σ | mπ₂ ↓σ⊑ | mπ₂ .syn | mπ₂ .valid | mπ₂ .type
... | □ | ⊑□ | ⇑□ | ⊑□ | _ = ⊥-elim (υ≢□ refl)
... | π₂ σ' | ⊑π₂ σ'⊑e | ⇑π₂ d x | υ⊑ϕ₂ | ϕ₂ isSlice ϕ₂⊑τ₂
  with syn-precision ⊑a-refl σ'⊑e D d
... | ⊑× {τ₁ = ϕ₁'} {τ₂ = ϕ₂'} ϕ₁'⊑τ₁ ϕ₂'⊑τ₂
  rewrite ⊔t-zeroᵣ {ϕ₁'} | ⊔t-zeroᵣ {ϕ₂'} with refl ← x
  = (s× , min×) , Eq.sym (π₂tm-↓σ s×)
  where
    s× = (σ' isSlice σ'⊑e) ⇑ (↑ ϕ₁'⊑τ₁) ×ₛ (↑ ϕ₂'⊑τ₂) ∈ d ⊒ ⊑× ⊑□ υ⊑ϕ₂
    min× : IsMinimal s×
    min× t t⊑s× = π₂-inj (Eq.trans (min (π₂tm t) p) (π₂tm-↓σ t))
      where
        p : _⊑_ ((π₂tm t) ↓σ) (π₂ σ')
        p rewrite π₂tm-↓σ t = ⊑π₂ t⊑s×
... | ⊑□ rewrite ⊔t-zeroₗ {□ × □} with refl ← x with ⊑□ ← υ⊑ϕ₂ = ⊥-elim (υ≢□ refl)

Λtm : ∀ {n Γ e τ} {D : suc n , shiftΓ 1 Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
    → FixedAssmsSynSlice D υ → FixedAssmsSynSlice (⇑Λ D) (∀·ₛ υ)
Λtm s = Λₛ (s ↓σₛ) ⇑ ∀·ₛ (s .type) ∈ ⇑Λ (s .syn) ⊒ ⊑∀ (s .valid)

tmin-Λ-decomposability
  : ∀ {n Γ e τ} {D : suc n , shiftΓ 1 Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
      ((mΛ , _) : MinFixedAssmsSynSlice (⇑Λ D) (∀·ₛ υ))
    → Σ[ (m , _) ∈ MinFixedAssmsSynSlice D υ ]
        mΛ ≈ Λtm m
tmin-Λ-decomposability (mΛ , min)
  with mΛ ↓σ | mΛ ↓σ⊑ | mΛ .syn | mΛ .valid | mΛ ↓ϕ⊑
... | □ | ⊑□ | ⇑□ | () | _
... | Λ σ' | ⊑Λ σ'⊑e | ⇑Λ d | ⊑∀ υ⊑ϕ | ⊑∀ ϕ⊑τ
  = (s , min-s) , refl
  where
    s = (σ' isSlice σ'⊑e) ⇑ ↑ ϕ⊑τ ∈ d ⊒ υ⊑ϕ
    min-s : IsMinimal s
    min-s t t⊑s = Λ-inj (min (Λtm t) (⊑Λ t⊑s))

ι₁tm : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
     → FixedAssmsSynSlice D υ → FixedAssmsSynSlice (⇑ι₁ D) (υ +ₛ ⊥ₛ)
ι₁tm s = ι₁ₛ (s ↓σₛ) ⇑ (s .type +ₛ ⊥ₛ) ∈ ⇑ι₁ (s .syn) ⊒ ⊑+ (s .valid) ⊑□

tmin-ι₁-decomposability
  : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
      ((mι , _) : MinFixedAssmsSynSlice (⇑ι₁ D) (υ +ₛ ⊥ₛ))
    → Σ[ (m , _) ∈ MinFixedAssmsSynSlice D υ ]
        mι ≈ ι₁tm m
tmin-ι₁-decomposability (mι , min)
  with mι ↓σ | mι ↓σ⊑ | mι .syn | mι .valid | mι ↓ϕ⊑
... | □ | ⊑□ | ⇑□ | () | _
... | ι₁ σ' | ⊑ι₁ σ'⊑e | ⇑ι₁ d | ⊑+ υ⊑ϕ _ | ⊑+ ϕ⊑τ _
  = (s , min-s) , refl
  where
    s = (σ' isSlice σ'⊑e) ⇑ ↑ ϕ⊑τ ∈ d ⊒ υ⊑ϕ
    min-s : IsMinimal s
    min-s t t⊑s = ι₁-inj (min (ι₁tm t) (⊑ι₁ t⊑s))

ι₂tm : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
     → FixedAssmsSynSlice D υ → FixedAssmsSynSlice (⇑ι₂ D) (⊥ₛ +ₛ υ)
ι₂tm s = ι₂ₛ (s ↓σₛ) ⇑ (⊥ₛ +ₛ s .type) ∈ ⇑ι₂ (s .syn) ⊒ ⊑+ ⊑□ (s .valid)

tmin-ι₂-decomposability
  : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
      ((mι , _) : MinFixedAssmsSynSlice (⇑ι₂ D) (⊥ₛ +ₛ υ))
    → Σ[ (m , _) ∈ MinFixedAssmsSynSlice D υ ]
        mι ≈ ι₂tm m
tmin-ι₂-decomposability (mι , min)
  with mι ↓σ | mι ↓σ⊑ | mι .syn | mι .valid | mι ↓ϕ⊑
... | □ | ⊑□ | ⇑□ | () | _
... | ι₂ σ' | ⊑ι₂ σ'⊑e | ⇑ι₂ d | ⊑+ _ υ⊑ϕ | ⊑+ _ ϕ⊑τ
  = (s , min-s) , refl
  where
    s = (σ' isSlice σ'⊑e) ⇑ ↑ ϕ⊑τ ∈ d ⊒ υ⊑ϕ
    min-s : IsMinimal s
    min-s t t⊑s = ι₂-inj (min (ι₂tm t) (⊑ι₂ t⊑s))

∘tm : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁ ⇒ τ₂} {D₂ : n , Γ ⊢ e₂ ⇓ τ₁}
        {υ : ⌊ τ₂ ⌋}
    → FixedAssmsSynSlice D₁ (⊥ₛ ⇒ₛ υ)
    → FixedAssmsSynSlice (⇑∘ D₁ ⊔□⇒□ D₂) υ
∘tm s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑⇒ ⊑□ υ⊑ϕ₂ | ⊑⇒ {τ₁ = ϕ₁} {τ₂ = ϕ₂} _ ϕ₂⊑τ₂ | d
  = ∘ₛ (s ↓σₛ) ⊥ₛ ⇑ ↑ ϕ₂⊑τ₂ ∈ ⇑∘ d (⊔□⇒□ {ϕ₁} {ϕ₂}) (⇓Sub ⇑□ ~?₁) ⊒ υ⊑ϕ₂

∘tm-↓σ : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁ ⇒ τ₂} (D₂ : n , Γ ⊢ e₂ ⇓ τ₁)
           {υ : ⌊ τ₂ ⌋}
         (s : FixedAssmsSynSlice D₁ (⊥ₛ ⇒ₛ υ))
       → (∘tm {D₂ = D₂} s) ↓σ ≡ (s ↓σ) ∘ □
∘tm-↓σ _ s with s .valid | s ↓ϕ⊑ | s .syn
... | ⊑⇒ ⊑□ _ | ⊑⇒ _ _ | _ = refl

tmin-∘-decomposability
  : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁ ⇒ τ₂} {D₂ : n , Γ ⊢ e₂ ⇓ τ₁}
      {υ : ⌊ τ₂ ⌋}
    → υ .↓ ≢ □
    → ((m∘ , _) : MinFixedAssmsSynSlice (⇑∘ D₁ ⊔□⇒□ D₂) υ)
    → Σ[ (m⇒ , _) ∈ MinFixedAssmsSynSlice D₁ (⊥ₛ ⇒ₛ υ) ]
        m∘ ≈ ∘tm m⇒
tmin-∘-decomposability {D₁ = D₁} {D₂ = D₂} υ≢□ (m∘ , min)
  with m∘ ↓σ | m∘ ↓σ⊑ | m∘ .syn | m∘ .valid | m∘ .type
... | □ | ⊑□ | ⇑□ | ⊑□ | _ = ⊥-elim (υ≢□ refl)
... | σf ∘ σa | ⊑∘ σ₁⊑e₁ σ₂⊑e₂ | ⇑∘ d₁ isfun da | υ⊑ϕ₂ | ϕ₂ isSlice ϕ₂⊑τ₂
  with syn-precision ⊑a-refl σ₁⊑e₁ D₁ d₁
... | ⊑⇒ {τ₁ = ϕ₁'} {τ₂ = ϕ₂'} ϕ₁'⊑τ₁ ϕ₂'⊑τ₂
  rewrite ⊔t-zeroᵣ {ϕ₁'} | ⊔t-zeroᵣ {ϕ₂'} with refl ← isfun
  = (s⇒ , min⇒) , min (∘tm s⇒) p
  where
    s⇒ = (σf isSlice σ₁⊑e₁) ⇑ (↑ ϕ₁'⊑τ₁) ⇒ₛ (↑ ϕ₂'⊑τ₂) ∈ d₁ ⊒ ⊑⇒ ⊑□ υ⊑ϕ₂
    p : _⊑_ ((∘tm {D₂ = D₂} s⇒) ↓σ) (σf ∘ σa)
    p rewrite ∘tm-↓σ D₂ s⇒ = ⊑∘ ⊑e-refl ⊑□
    min⇒ : IsMinimal s⇒
    min⇒ t t⊑s⇒ = ∘-injₗ (Eq.trans (min (∘tm {D₂ = D₂} t) q) (∘tm-↓σ D₂ t))
      where
        q : _⊑_ ((∘tm {D₂ = D₂} t) ↓σ) (σf ∘ σa)
        q rewrite ∘tm-↓σ D₂ t = ⊑∘ t⊑s⇒ ⊑□
... | ⊑□ rewrite ⊔t-zeroₗ {□ ⇒ □} with refl ← isfun with ⊑□ ← υ⊑ϕ₂ = ⊥-elim (υ≢□ refl)

tmin-∘-arg-⊥
  : ∀ {n Γ e₁ e₂ τ₁ τ₂} {D₁ : n , Γ ⊢ e₁ ⇑ τ₁ ⇒ τ₂} {D₂ : n , Γ ⊢ e₂ ⇓ τ₁}
      {υ : ⌊ τ₂ ⌋}
    → υ .↓ ≢ □
    → (m : MinFixedAssmsSynSlice (⇑∘ D₁ ⊔□⇒□ D₂) υ)
    → ∃[ σf ] (m .proj₁) ↓σ ≡ σf ∘ □
tmin-∘-arg-⊥ {D₂ = D₂} υ≢□ m
  with tmin-∘-decomposability υ≢□ m
... | (m⇒ , _) , eq = (m⇒ ↓σ) , Eq.trans eq (∘tm-↓σ D₂ m⇒)

<>tm : ∀ {n Γ e τ' σ} {D : n , Γ ⊢ e ⇑ ∀· τ'} {wf : n ⊢wf σ} {υ₂ : ⌊ τ' ⌋}
         {υ : ⌊ [ zero ↦ σ ] τ' ⌋}
     → (ϕ₁ : ⌊ σ ⌋) → υ ⊑ₛ subₛ ϕ₁ υ₂
     → FixedAssmsSynSlice D (∀·ₛ υ₂)
     → FixedAssmsSynSlice (⇑<> D (⊔□∀□ {τ'}) wf) υ
<>tm {D = D} {wf = wf} {υ = υ} ϕ₁ υ⊑sub s with s ↓ϕ | s .valid | s ↓ϕ⊑ | s .syn
... | ∀· ϕ' | ⊑∀ υ'⊑ϕ' | ⊑∀ ϕ'⊑τ' | d
  = <>ₛ (s ↓σₛ) ϕ₁ ⇑ ↑ (sub-⊑ zero (ϕ₁ .proof) ϕ'⊑τ')
    ∈ ⇑<> d (⊔□∀□ {ϕ'}) (wf-⊑ wf (ϕ₁ .proof))
    ⊒ ⊑t-trans υ⊑sub (sub-⊑ zero ⊑t-refl υ'⊑ϕ')

<>tm-↓σ : ∀ {n Γ e τ' σ} {D : n , Γ ⊢ e ⇑ ∀· τ'} (wf : n ⊢wf σ) {υ₂ : ⌊ τ' ⌋}
            {υ : ⌊ [ zero ↦ σ ] τ' ⌋}
            (ϕ₁ : ⌊ σ ⌋) (υ⊑sub : υ ⊑ₛ subₛ ϕ₁ υ₂)
            (s : FixedAssmsSynSlice D (∀·ₛ υ₂))
          → (<>tm {D = D} {wf = wf} {υ = υ} ϕ₁ υ⊑sub s) ↓σ ≡ (s ↓σ) < ϕ₁ .↓ >
<>tm-↓σ {D = D} wf {υ = υ} ϕ₁ υ⊑sub s with s ↓ϕ | s .valid | s ↓ϕ⊑ | s .syn
... | ∀· _ | ⊑∀ _ | ⊑∀ _ | _ = refl

tmin-<>-decomposability
  : ∀ {n Γ e τ' σ} {D : n , Γ ⊢ e ⇑ ∀· τ'} {wf : n ⊢wf σ}
      {υ : ⌊ [ zero ↦ σ ] τ' ⌋}
    → υ .↓ ≢ □
    → ((m<> , _) : MinFixedAssmsSynSlice (⇑<> D (⊔□∀□ {τ'}) wf) υ)
    → ∃[ υ' ] ∃[ ϕ₁ ]
      Σ[ (m∀ , _) ∈ MinFixedAssmsSynSlice D (∀·ₛ υ') ]
      Σ[ υsub ∈ υ ⊑ₛ subₛ ϕ₁ υ' ]
        m<> ≈ <>tm ϕ₁ υsub m∀
tmin-<>-decomposability {D = D} {wf = wf} {υ = υ} υ≢□ (m<> , min)
  with m<> ↓σ | m<> ↓σ⊑ | m<> .syn | m<> .valid | m<> .type
... | □ | ⊑□ | ⇑□ | ⊑□ | _ = ⊥-elim (υ≢□ refl)
... | σ' < σ_τ > | ⊑<> σ'⊑e σ_τ⊑σ | ⇑<> d' isfun wf' | υ⊑ϕ | ϕ isSlice ϕ⊑τ
  with syn-precision ⊑a-refl σ'⊑e D d'
... | ⊑∀ {τ = ϕ''} ϕ''⊑τ'
  rewrite ⊔t-zeroᵣ {ϕ''} with refl ← isfun
  = ↑ ϕ''⊑τ' , ↑ σ_τ⊑σ , (s∀ , min∀) , υ⊑ϕ
    , min (<>tm {D = D} {wf = wf} {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ s∀) p
  where
    s∀ = (σ' isSlice σ'⊑e) ⇑ ∀·ₛ (↑ ϕ''⊑τ') ∈ d' ⊒ ⊑t-refl
    p : _⊑_ ((<>tm {D = D} {wf = wf} {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ s∀) ↓σ) (σ' < σ_τ >)
    p rewrite <>tm-↓σ {D = D} wf {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ s∀ = ⊑<> ⊑e-refl ⊑t-refl
    min∀ : IsMinimal s∀
    min∀ t t⊑s∀ = <>-injₗ (Eq.trans (min (<>tm {D = D} {wf = wf} {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ t) q)
                                    (<>tm-↓σ {D = D} wf {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ t))
      where
        q : _⊑_ ((<>tm {D = D} {wf = wf} {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ t) ↓σ) (σ' < σ_τ >)
        q rewrite <>tm-↓σ {D = D} wf {υ = υ} (↑ σ_τ⊑σ) υ⊑ϕ t = ⊑<> t⊑s∀ ⊑t-refl
... | ⊑□ rewrite ⊔t-zeroₗ {∀· □} with refl ← isfun with ⊑□ ← υ⊑ϕ = ⊥-elim (υ≢□ refl)

λ:tm : ∀ {n Γ e τ₁ τ₂} {wf : n ⊢wf τ₁} {D : n , (τ₁ ∷ Γ) ⊢ e ⇑ τ₂} {υ₁ : ⌊ τ₁ ⌋}
     → (ϕ₁ : ⌊ τ₁ ⌋) → υ₁ ⊑ₛ ϕ₁
     → {υ₂ : ⌊ (↾ψ D (ϕ₁ ∷ₛ ⊤ₛ)) .↓ ⌋}
     → FixedAssmsSynSlice (↾D D (ϕ₁ ∷ₛ ⊤ₛ)) υ₂
     → FixedAssmsSynSlice (⇑λ: wf D) (υ₁ ⇒ₛ weaken ((↾ψ D (ϕ₁ ∷ₛ ⊤ₛ)) .proof) υ₂)
λ:tm {wf = wf} {D = D} ϕ₁ υ₁⊑ϕ₁ s
  = λ:ₛ ϕ₁ (s ↓σₛ) ⇑ (ϕ₁ ⇒ₛ weaken ((↾ψ D (ϕ₁ ∷ₛ ⊤ₛ)) .proof) (s .type))
    ∈ ⇑λ: (wf-⊑ wf (ϕ₁ .proof)) (s .syn)
    ⊒ ⊑⇒ υ₁⊑ϕ₁ (s .valid)

tmin-λ:-decomposability
  : ∀ {n Γ e τ₁ τ₂} {wf : n ⊢wf τ₁} {D : n , (τ₁ ∷ Γ) ⊢ e ⇑ τ₂}
      {υ₁ : ⌊ τ₁ ⌋} {υ₂ : ⌊ τ₂ ⌋}
      ((mλ , _) : MinFixedAssmsSynSlice (⇑λ: wf D) (υ₁ ⇒ₛ υ₂))
    → Σ[ ϕ₁ ∈ ⌊ τ₁ ⌋ ]
      Σ[ υ₁⊑ϕ₁ ∈ υ₁ ⊑ₛ ϕ₁ ]
      Σ[ υ₂' ∈ ⌊ (↾ψ D (ϕ₁ ∷ₛ ⊤ₛ)) .↓ ⌋ ]
      Σ[ υ₂⊑υ₂' ∈ υ₂ ⊑ₛ υ₂' ]
      Σ[ (m₂ , _) ∈ MinFixedAssmsSynSlice (↾D D (ϕ₁ ∷ₛ ⊤ₛ)) υ₂' ]
        mλ ↓σ ≡ (λ:tm {wf = wf} {D = D} {υ₁ = υ₁} ϕ₁ υ₁⊑ϕ₁ m₂) ↓σ
tmin-λ:-decomposability {wf = wf} {D = D} {υ₁ = υ₁} (mλ , min)
  with mλ ↓σ | mλ ↓σ⊑ | mλ .syn | mλ .valid | mλ ↓ϕ⊑
... | □ | ⊑□ | ⇑□ | () | _
... | λ: ϕ₁ ⇒ σ₂ | ⊑λ ϕ₁⊑τ₁ σ₂⊑e | ⇑λ: wf' d₂ | ⊑⇒ υ₁⊑ϕ₁ υ₂⊑ϕ₂ | ⊑⇒ _ ϕ₂⊑τ₂
  = ϕ₁ₛ , υ₁⊑ϕ₁ , (s₂ .type) , υ₂⊑ϕ₂ , (s₂ , min₂) , refl
  where
    ϕ₁ₛ = ↑ ϕ₁⊑τ₁
    γ = ϕ₁ₛ ∷ₛ ⊤ₛ
    ϕ₂⊑↾ = syn-precision ⊑a-refl σ₂⊑e (↾D D γ) d₂
    s₂ : FixedAssmsSynSlice (↾D D γ) (↑ ϕ₂⊑↾)
    s₂ = (σ₂ isSlice σ₂⊑e) ⇑ ↑ ϕ₂⊑↾ ∈ d₂ ⊒ ⊑t-refl
    min₂ : IsMinimal s₂
    min₂ t t⊑s₂
      = λ:-injᵣ (min (FixedAssmsSynSlice.reindex (λ:tm {wf = wf} {D = D} {υ₁ = υ₁} ϕ₁ₛ υ₁⊑ϕ₁ t)
                        (⊑⇒ υ₁⊑ϕ₁ (⊑t-trans υ₂⊑ϕ₂ (t .valid))))
                     (⊑λ ⊑t-refl t⊑s₂))

deftm : ∀ {n Γ e' e τ' τ} {D₁ : n , Γ ⊢ e' ⇑ τ'} {D₂ : n , (τ' ∷ Γ) ⊢ e ⇑ τ}
          {υ₁ : ⌊ τ' ⌋}
      → (s₁ : FixedAssmsSynSlice D₁ υ₁)
      → {υ₂ : ⌊ (↾ψ D₂ (s₁ .type ∷ₛ ⊤ₛ)) .↓ ⌋}
      → FixedAssmsSynSlice (↾D D₂ (s₁ .type ∷ₛ ⊤ₛ)) υ₂
      → FixedAssmsSynSlice (⇑def D₁ D₂) (weaken ((↾ψ D₂ (s₁ .type ∷ₛ ⊤ₛ)) .proof) υ₂)
deftm {D₂ = D₂} s₁ s₂
  = defₛ (s₁ ↓σₛ) (s₂ ↓σₛ) ⇑ weaken ((↾ψ D₂ (s₁ .type ∷ₛ ⊤ₛ)) .proof) (s₂ .type)
    ∈ ⇑def (s₁ .syn) (s₂ .syn) ⊒ s₂ .valid

tmin-def-decomposability
  : ∀ {n Γ e' e τ' τ} {D₁ : n , Γ ⊢ e' ⇑ τ'} {D₂ : n , (τ' ∷ Γ) ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
    → υ .↓ ≢ □
    → ((mdef , _) : MinFixedAssmsSynSlice (⇑def D₁ D₂) υ)
    → Σ[ ψ₁ ∈ ⌊ τ' ⌋ ]
      Σ[ (m₁ , _) ∈ MinFixedAssmsSynSlice D₁ ψ₁ ]
      Σ[ υ' ∈ ⌊ (↾ψ D₂ (m₁ .type ∷ₛ ⊤ₛ)) .↓ ⌋ ]
      Σ[ υ⊑υ' ∈ υ ⊑ₛ υ' ]
      Σ[ (m₂ , _) ∈ MinFixedAssmsSynSlice (↾D D₂ (m₁ .type ∷ₛ ⊤ₛ)) υ' ]
        mdef ↓σ ≡ (deftm {D₁ = D₁} {D₂ = D₂} {υ₁ = ψ₁} m₁ m₂) ↓σ
tmin-def-decomposability {D₁ = D₁} {D₂ = D₂} υ≢□ (mdef , min)
  with mdef ↓σ | mdef ↓σ⊑ | mdef .syn | mdef .valid | mdef ↓ϕ⊑
... | □ | ⊑□ | ⇑□ | ⊑□ | _ = ⊥-elim (υ≢□ refl)
... | def σ₁ ⊢ σ₂ | ⊑def σ₁⊑e' σ₂⊑e | ⇑def d₁ d₂ | υ⊑ψ₂ | ψ₂⊑τ
  = (s₁ .type) , (s₁ , min₁) , (s₂ .type) , υ⊑ψ₂ , (s₂ , min₂) , refl
  where
    ψ₁⊑τ' = syn-precision ⊑a-refl σ₁⊑e' D₁ d₁
    s₁ : FixedAssmsSynSlice D₁ (↑ ψ₁⊑τ')
    s₁ = (σ₁ isSlice σ₁⊑e') ⇑ ↑ ψ₁⊑τ' ∈ d₁ ⊒ ⊑t-refl
    γ = (s₁ .type) ∷ₛ ⊤ₛ
    ψ₂⊑↾ = syn-precision ⊑a-refl σ₂⊑e (↾D D₂ γ) d₂
    s₂ : FixedAssmsSynSlice (↾D D₂ γ) (↑ ψ₂⊑↾)
    s₂ = (σ₂ isSlice σ₂⊑e) ⇑ ↑ ψ₂⊑↾ ∈ d₂ ⊒ ⊑t-refl
    min₂ : IsMinimal s₂
    min₂ t t⊑s₂
      = def-injᵣ (min (FixedAssmsSynSlice.reindex
                         (deftm {D₁ = D₁} {D₂ = D₂} s₁ t)
                         (⊑t-trans υ⊑ψ₂ (t .valid)))
                      (⊑def ⊑e-refl t⊑s₂))
    min₁ : IsMinimal s₁
    min₁ t t⊑s₁ = def-injₗ (min cand (⊑def t⊑s₁ ⊑e-refl))
      where
        eqt : (t .type) .↓ ≡ (s₁ .type) .↓
        eqt = ⊑.antisym {Typ} (syn-precision ⊑a-refl t⊑s₁ d₁ (t .syn)) (t .valid)
        d₂' = subst (λ x → _ , x ∷ _ ⊢ σ₂ ⇑ _) (Eq.sym eqt) d₂
        cand = defₛ (t ↓σₛ) (σ₂ isSlice σ₂⊑e) ⇑ ↑ ψ₂⊑τ
               ∈ ⇑def (t .syn) d₂' ⊒ υ⊑ψ₂
