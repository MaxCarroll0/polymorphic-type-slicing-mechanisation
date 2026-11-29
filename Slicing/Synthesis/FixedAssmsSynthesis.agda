open import Data.Nat hiding (_+_; _⊔_)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax; ∃-syntax) renaming (_×_ to _∧_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; _≢_; refl; subst)
import Relation.Binary.Construct.On as On
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_on_)
open import Core
open import Semantics.Statics
open import Semantics.Graduality using (static-gradual-syn; syn-precision)
open import Slicing.Synthesis.Synthesis using
  (IsMinimal; SynSlice_◂_; MinSynSlice_◂_; ⊤-syn; minExists;
   _↓γₛ; _↓σₛ; _↓σ⊑; _↓ϕₛ; _↓ϕ⊑)

-- Term-minimal slices: the SynSlice specialisation that holds the assumption context fixed.
-- POPL: §8.2 Term-Minimal Slices (Definitions 8.1, 8.2).
module Slicing.Synthesis.FixedAssmsSynthesis where

-- Fixed-context synthesis slice: full context, minimal expression
record FixedAssmsSynSlice {n : ℕ} {Γ : Assms} {e : Exp} {τ : Typ}
                    (D : n , Γ ⊢ e ⇑ τ) (υ : ⌊ τ ⌋) : Set where
  constructor _⇑_∈_⊒_
  field
    expₛ  : ⌊ e ⌋
    type  : ⌊ τ ⌋
    syn   : n , Γ ⊢ expₛ .↓ ⇑ type .↓
    valid : υ ⊑ₛ type

  ↓σ = expₛ .↓
  ↓σₛ = expₛ
  ↓σ⊑ = expₛ .proof

  ↓ϕ = type .↓
  ↓ϕₛ = type
  ↓ϕ⊑ = type .proof

  reindex : ∀ {υ'} → υ' ⊑ₛ type → FixedAssmsSynSlice D υ'
  reindex p = record { expₛ = expₛ; type = type; syn = syn; valid = p }

open FixedAssmsSynSlice public
  renaming ( ↓σ to _↓σ; ↓σₛ to _↓σₛ; ↓σ⊑ to _↓σ⊑
           ; ↓ϕ to _↓ϕ; ↓ϕₛ to _↓ϕₛ; ↓ϕ⊑ to _↓ϕ⊑)
infix 10 FixedAssmsSynSlice
infix 10 _⇑_∈_⊒_

instance
  fixedassms-syn-slice-precision : ∀ {n Γ e τ υ} {D : n , Γ ⊢ e ⇑ τ}
    → HasPrecision (FixedAssmsSynSlice D υ)
  fixedassms-syn-slice-precision = record
    { _≈_               = _≈_ on _↓σ
    ; _⊑_               = _⊑_ on _↓σ
    ; isDecPartialOrder = On.isDecPartialOrder _↓σ
        (HasPrecision.isDecPartialOrder exp-precision)
    }

⊥-fixedassms-syn : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} → FixedAssmsSynSlice D ⊥ₛ
⊥-fixedassms-syn = ⊥ₛ ⇑ ⊥ₛ ∈ ⇑□ ⊒ ⊑□

⊤-fixedassms-syn : ∀ {n Γ e τ} (D : n , Γ ⊢ e ⇑ τ) → FixedAssmsSynSlice D ⊤ₛ
⊤-fixedassms-syn {τ = τ} D = (⊤ₛ ⇑ ⊤ₛ ∈ D ⊒ ⊑ₛ.refl {A = Typ} {x = ⊤ₛ {a = τ}})

MinFixedAssmsSynSlice : ∀ {n Γ e τ} → (D : n , Γ ⊢ e ⇑ τ) → ⌊ τ ⌋ → Set
MinFixedAssmsSynSlice D υ = Σ[ s ∈ FixedAssmsSynSlice D υ ] IsMinimal s

ExactFixedAssmsSynSlice : ∀ {n Γ e τ} (D : n , Γ ⊢ e ⇑ τ) (υ : ⌊ τ ⌋) → Set
ExactFixedAssmsSynSlice D υ = Σ[ s ∈ FixedAssmsSynSlice D υ ] s .type ⊑ₛ υ

open ⊑ {A = Assms} using () renaming (refl to ⊑a-refl)

static-gradual-syn-exp
  : ∀ {n Γ e τ} → (D : n , Γ ⊢ e ⇑ τ)
    → (σₛ : ⌊ e ⌋)
    → Σ[ ϕ ∈ ⌊ τ ⌋ ] n , Γ ⊢ σₛ .↓ ⇑ ϕ .↓
static-gradual-syn-exp {Γ = Γ} D σₛ
  with static-gradual-syn (⊑a-refl {x = Γ}) (σₛ .proof) D
...  | ϕt , (d , ϕt⊑τ) = ↑ ϕt⊑τ , d

syn-precision-exp
  : ∀ {n Γ e τ} (D : n , Γ ⊢ e ⇑ τ)
    → (σₛ : ⌊ e ⌋) → ∀ {υ}
    → _
    → υ ⊑ τ
syn-precision-exp {Γ = Γ} D σₛ
  = syn-precision (⊑a-refl {x = Γ}) (σₛ .proof) D

infixl 6 _⊔fixsyn_
_⊔fixsyn_ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ₁ υ₂}
           → FixedAssmsSynSlice D υ₁ → FixedAssmsSynSlice D υ₂
           → FixedAssmsSynSlice D (υ₁ ⊔ₛ υ₂)
_⊔fixsyn_ {τ = τ} {D = D} {υ₁} {υ₂}
  (σₛ₁ ⇑ ϕ₁ ∈ d₁ ⊒ υ₁⊑ϕ₁) (σₛ₂ ⇑ ϕ₂ ∈ d₂ ⊒ υ₂⊑ϕ₂)
  with static-gradual-syn-exp D (σₛ₁ ⊔ₛ σₛ₂) in eq
...  | ϕ⊔ , d⊔ = σₛ₁ ⊔ₛ σₛ₂ ⇑ ϕ⊔ ∈ d⊔ ⊒ υ⊔⊑ϕ⊔
                 where open ⊑ₛ {a = τ}
                       open ⊑ₛLat {a = τ}
                       υ₁⊑ϕ⊔ = begin υ₁ ⊑⟨ υ₁⊑ϕ₁ ⟩
                                     ϕ₁ ⊑⟨ syn-precision-exp d⊔
                                           (↑ (⊑ₛLat.x⊑ₛx⊔ₛy σₛ₁ σₛ₂)) d₁ ⟩
                                     ϕ⊔ ∎
                       υ₂⊑ϕ⊔ = begin υ₂ ⊑⟨ υ₂⊑ϕ₂ ⟩
                                     ϕ₂ ⊑⟨ syn-precision-exp d⊔
                                           (↑ (⊑ₛLat.y⊑ₛx⊔ₛy σₛ₁ σₛ₂)) d₂ ⟩
                                     ϕ⊔ ∎
                       υ⊔⊑ϕ⊔ = ⊔ₛ-least {υ₁} {υ₂} {ϕ⊔}
                                        υ₁⊑ϕ⊔ υ₂⊑ϕ⊔


-- Well-foundedness of strict precision on FixedAssmsSynSlices (finite lattice)
private
  _⊏ᶠ_ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
        → FixedAssmsSynSlice D υ → FixedAssmsSynSlice D υ → Set
  _⊏ᶠ_ = ⊑._⊏_ ⦃ fixedassms-syn-slice-precision ⦄

postulate
  ⊏-wf-fixedassms : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
    → WellFounded (_⊏ᶠ_ {D = D} {υ = υ})
  minimal?-fixedassms : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
    → (s : FixedAssmsSynSlice D υ)
    → IsMinimal s ⊎ (Σ[ s' ∈ FixedAssmsSynSlice D υ ] s' ⊏ᶠ s)

-- Every FixedAssmsSynSlice has a minimal element below it.
-- By well-founded recursion on strict expression precision.
minFixedAssmsExists
  : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ : ⌊ τ ⌋}
    (s : FixedAssmsSynSlice D υ)
    → Σ[ (m , _) ∈ MinFixedAssmsSynSlice D υ ]
         m ⊑ s
minFixedAssmsExists {D = D} {υ = υ} s = go s (⊏-wf-fixedassms s)
  where
  go : (s : FixedAssmsSynSlice D υ) → Acc _⊏ᶠ_ s
     → Σ[ (m , _) ∈ MinFixedAssmsSynSlice D υ ] m ⊑ s
  go s a with minimal?-fixedassms s
  go s _        | inj₁ min-s       = (s , min-s) , ⊑.refl {Exp}
  go s (acc rs) | inj₂ (s' , s'⊏s) =
    let ((m , min-m) , m⊑s') = go s' (rs s'⊏s)
    in (m , min-m) , ⊑.trans {Exp} m⊑s' (proj₁ s'⊏s)

-- Term-minimal (Γ fixed) paired with the minimal assumption slice that its
-- expression needs: retype the fixed witness's own expression as a fresh
-- synthesis problem and take its joint (Γ,e)-minimal slice.  AnaSliceCalc's
-- leaves need both components: the fixed side bounds the expression against
-- any Γ-fixed candidate, the joint side bounds the context against any
-- candidate typing that same expression.  Built entirely from the existing
-- generic existence theorems above and in Synthesis.agda — no new postulates.
record MinJointFixedAssmsSynSlice {n : ℕ} {Γ : Assms} {e : Exp} {τ : Typ}
                    (D : n , Γ ⊢ e ⇑ τ) (υ : ⌊ τ ⌋) : Set where
  field
    fixed     : FixedAssmsSynSlice D υ
    fixed-min : IsMinimal fixed
    joint     : SynSlice (fixed .syn) ◂ (↑ {A = Typ} (fixed .valid))
    joint-min : IsMinimal joint
open MinJointFixedAssmsSynSlice public

minJointFixedAssmsExists
  : ∀ {n Γ e τ} (D : n , Γ ⊢ e ⇑ τ) (υ : ⌊ τ ⌋)
  → MinJointFixedAssmsSynSlice D υ
minJointFixedAssmsExists D υ
  with minFixedAssmsExists (FixedAssmsSynSlice.reindex (⊤-fixedassms-syn D) (⊤ₛ-max υ))
... | (fx , fx-min) , _
  with minExists (SynSlice_◂_.reindex (⊤-syn (fx .syn)) (⊤ₛ-max (↑ {A = Typ} (fx .valid))))
... | (jt , jt-min) , _
  = record { fixed = fx ; fixed-min = fx-min ; joint = jt ; joint-min = jt-min }

-- The joint slice's expression/type are slices of the fixed witness's own
-- (already-sliced) expression/type; compose the two slicings back down to
-- single slices of the original expression/type.
joint-σ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} → MinJointFixedAssmsSynSlice D υ → ⌊ e ⌋
joint-σ f = SynSlice_◂_.↓σₛ (f .joint) .↓ isSlice
              ⊑.trans {Exp} (SynSlice_◂_.↓σ⊑ (f .joint)) (f .fixed .expₛ .proof)

joint-γ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} → MinJointFixedAssmsSynSlice D υ → ⌊ Γ ⌋
joint-γ f = SynSlice_◂_.↓γₛ (f .joint)

joint-ψ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} → MinJointFixedAssmsSynSlice D υ → ⌊ τ ⌋
joint-ψ f = (SynSlice_◂_.type (f .joint)) .↓ isSlice
              ⊑.trans {Typ} (SynSlice_◂_.↓ϕ⊑ (f .joint)) (f .fixed .type .proof)

joint-syn : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} (f : MinJointFixedAssmsSynSlice D υ)
          → n , (joint-γ f) .↓ ⊢ (joint-σ f) .↓ ⇑ (joint-ψ f) .↓
joint-syn f = SynSlice_◂_.syn (f .joint)

joint-valid : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} (f : MinJointFixedAssmsSynSlice D υ)
            → υ ⊑ₛ joint-ψ f
joint-valid f = SynSlice_◂_.valid (f .joint)

joint-synslice : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} (f : MinJointFixedAssmsSynSlice D υ)
               → SynSlice D ◂ υ
joint-synslice f = record
  { progₛ = (joint-γ f) ,ₛ (joint-σ f) ; type = joint-ψ f
  ; syn = joint-syn f ; valid = joint-valid f }

-- The joint slice's expression is never smaller than the term-minimal one:
-- weakening it up to the full context gives a Γ-fixed candidate, which by
-- fixed-min's own minimality must equal the term-minimal expression exactly.
joint-σ-fixed-≡ : ∀ {n Γ e τ} {D : n , Γ ⊢ e ⇑ τ} {υ} (f : MinJointFixedAssmsSynSlice D υ)
                 → (joint-σ f) .↓ ≡ (f .fixed .expₛ) .↓
joint-σ-fixed-≡ f
  with static-gradual-syn (⊑.refl {A = Assms}) (SynSlice_◂_.↓σ⊑ (f .joint)) (f .fixed .syn)
... | ψ' , d' , ψ'⊑ψ
  with f .fixed-min
         ((joint-σ f) ⇑ (↑ (⊑.trans {Typ} ψ'⊑ψ (f .fixed .type .proof))) ∈ d'
           ⊒ ⊑.trans {Typ} (joint-valid f)
               (syn-precision ((joint-γ f) .proof) (⊑.refl {A = Exp}) d' (joint-syn f)))
         (SynSlice_◂_.↓σ⊑ (f .joint))
... | eq = Eq.sym eq

