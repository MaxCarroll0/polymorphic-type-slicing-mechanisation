-- Metatheory of marked context classification: totality and erasure for marked contexts.
module Semantics.Marking.CtxMetatheory where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Core
open import Core.MExp
open import Core.MCtx
open import Semantics.Statics.CtxTyping using (CtxMode; Position; synPos; anaPos)
open import Semantics.Marking.Erasure
open import Semantics.Marking.Metatheory
open import Semantics.Marking.CtxMarking

-- Dissertation: Theorem S4.3 supp:thm:mctx-total (Totality of Marking for Contexts), §S4.
mctx-total-syn : ∀ {n} (Γ : Assms) (C : Ctx) → n ⊢wf-ann plug C □ →
                 ∃[ Č ] ∃[ τ ] ∃[ n' ] ∃[ Γ' ] ∃[ m ]
                   n , Γ ⊢ C ↬ Č at synPos τ ▷ n' , Γ' [ m ]
mctx-total-syn Γ C wfa
  with mark-total-syn Γ (plug C □) wfa
... | _ , τ , d
    with mplug-decompose-syn C d
...    | _ , Č , n' , Γ' , m , cls , _ , _ = Č , τ , n' , Γ' , m , cls

mctx-total-ana : ∀ {n} (Γ : Assms) (C : Ctx) (τ : Typ) → n ⊢wf-ann plug C □ →
                 ∃[ Č ] ∃[ n' ] ∃[ Γ' ] ∃[ m ]
                   n , Γ ⊢ C ↬ Č at anaPos τ ▷ n' , Γ' [ m ]
mctx-total-ana Γ C τ wfa
  with mark-total-ana Γ (plug C □) τ wfa
... | _ , d
    with mplug-decompose-ana C d
...    | _ , Č , n' , Γ' , m , cls , _ , _ = Č , n' , Γ' , m , cls

-- Dissertation: Theorem S4.4 supp:thm:mctx-erase (Erasure of Marking for Contexts), §S4.
mctx-erase : ∀ {n Γ C Č p n' Γ' m} →
             n , Γ ⊢ C ↬ Č at p ▷ n' , Γ' [ m ] → eraseCtx Č ≡ C
mctx-erase ms○ = refl
mctx-erase ma○ = refl
mctx-erase (maSub cls _) = mctx-erase cls
mctx-erase (maSub⇑ cls _) = mctx-erase cls
mctx-erase (msλ: _ cls) rewrite mctx-erase cls = refl
mctx-erase (maλ: _ _ _ cls) rewrite mctx-erase cls = refl
mctx-erase (maλ⇒ _ cls) rewrite mctx-erase cls = refl
mctx-erase (maλ⇒⇑ _ cls) rewrite mctx-erase cls = refl
mctx-erase (msλ⇒⇑ cls) rewrite mctx-erase cls = refl
mctx-erase (ms∘₁ cls _ d) rewrite mctx-erase cls | mark-wf-ana d = refl
mctx-erase (ms∘₁⇑ cls _ d) rewrite mctx-erase cls | mark-wf-ana d = refl
mctx-erase (ms∘₂ d _ cls) rewrite mark-wf-syn d | mctx-erase cls = refl
mctx-erase (ms∘₂⇑ d _ cls) rewrite mark-wf-syn d | mctx-erase cls = refl
mctx-erase (ms<>₁ cls _ _) rewrite mctx-erase cls = refl
mctx-erase (ms<>₁⇑ cls _ _) rewrite mctx-erase cls = refl
mctx-erase (ms&₁ cls d) rewrite mctx-erase cls | mark-wf-syn d = refl
mctx-erase (ms&₂ d cls) rewrite mark-wf-syn d | mctx-erase cls = refl
mctx-erase (ma&₁ _ cls d) rewrite mctx-erase cls | mark-wf-ana d = refl
mctx-erase (ma&₂ _ d cls) rewrite mark-wf-ana d | mctx-erase cls = refl
mctx-erase (maι₁ _ cls) rewrite mctx-erase cls = refl
mctx-erase (maι₂ _ cls) rewrite mctx-erase cls = refl
mctx-erase (msι₁ cls) rewrite mctx-erase cls = refl
mctx-erase (msι₂ cls) rewrite mctx-erase cls = refl
mctx-erase (mscase₀ cls _ d₁ d₂ _)
  rewrite mctx-erase cls | mark-wf-syn d₁ | mark-wf-syn d₂ = refl
mctx-erase (mscase₀⇑ cls _ d₁ d₂)
  rewrite mctx-erase cls | mark-wf-syn d₁ | mark-wf-syn d₂ = refl
mctx-erase (mscase₀≁ cls _ d₁ d₂ _)
  rewrite mctx-erase cls | mark-wf-syn d₁ | mark-wf-syn d₂ = refl
mctx-erase (mscase₁ d₀ _ cls d₂ _)
  rewrite mark-wf-syn d₀ | mctx-erase cls | mark-wf-syn d₂ = refl
mctx-erase (mscase₂ d₀ _ d₁ cls _)
  rewrite mark-wf-syn d₀ | mark-wf-syn d₁ | mctx-erase cls = refl
mctx-erase (mscase₁⇑ d₀ _ cls d₂)
  rewrite mark-wf-syn d₀ | mctx-erase cls | mark-wf-syn d₂ = refl
mctx-erase (mscase₂⇑ d₀ _ d₁ cls)
  rewrite mark-wf-syn d₀ | mark-wf-syn d₁ | mctx-erase cls = refl
mctx-erase (mscase₁≁ d₀ _ cls d₂ _)
  rewrite mark-wf-syn d₀ | mctx-erase cls | mark-wf-syn d₂ = refl
mctx-erase (mscase₂≁ d₀ _ d₁ cls _)
  rewrite mark-wf-syn d₀ | mark-wf-syn d₁ | mctx-erase cls = refl
mctx-erase (macase₀ cls _ d₁ d₂)
  rewrite mctx-erase cls | mark-wf-ana d₁ | mark-wf-ana d₂ = refl
mctx-erase (macase₀⇑ cls _ d₁ d₂)
  rewrite mctx-erase cls | mark-wf-ana d₁ | mark-wf-ana d₂ = refl
mctx-erase (macase₁ d₀ _ cls d₂)
  rewrite mark-wf-syn d₀ | mctx-erase cls | mark-wf-ana d₂ = refl
mctx-erase (macase₂ d₀ _ d₁ cls)
  rewrite mark-wf-syn d₀ | mark-wf-ana d₁ | mctx-erase cls = refl
mctx-erase (macase₁⇑ d₀ _ cls d₂)
  rewrite mark-wf-syn d₀ | mctx-erase cls | mark-wf-ana d₂ = refl
mctx-erase (macase₂⇑ d₀ _ d₁ cls)
  rewrite mark-wf-syn d₀ | mark-wf-ana d₁ | mctx-erase cls = refl
mctx-erase (msπ₁ cls _) rewrite mctx-erase cls = refl
mctx-erase (msπ₂ cls _) rewrite mctx-erase cls = refl
mctx-erase (msπ₁⇑ cls _) rewrite mctx-erase cls = refl
mctx-erase (msπ₂⇑ cls _) rewrite mctx-erase cls = refl
mctx-erase (msΛ cls) rewrite mctx-erase cls = refl
mctx-erase (msdef₁ cls d) rewrite mctx-erase cls | mark-wf-syn d = refl
mctx-erase (msdef₂ d cls) rewrite mark-wf-syn d | mctx-erase cls = refl
mctx-erase (madef₁ cls d) rewrite mctx-erase cls | mark-wf-ana d = refl
mctx-erase (madef₂ d cls) rewrite mark-wf-syn d | mctx-erase cls = refl
