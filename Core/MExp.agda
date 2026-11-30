-- Syntax of marked expressions MExp: unmarked terms plus annotation marks such as ⦅≁_⦆, ⦅▸⇒⦆, ⦅~⇒⦆, etc.
-- POPL: §7 Error Marking & Type Error Debugging.
module Core.MExp where

open import Data.Nat using (ℕ)
open import Core.Typ using (Typ)

-- Marked expressions
data MExp : Set where
  -- Embed unmarked expressions
  □          : MExp
  *          : MExp
  ⟨_⟩        : ℕ → MExp
  λ:_⇒_      : Typ → MExp → MExp -- TODO: Add error marks to types for free type vars
  λ⇒_        : MExp → MExp
  _∘_        : MExp → MExp → MExp
  _<_>       : MExp → Typ → MExp
  _&_        : MExp → MExp → MExp
  ι₁         : MExp → MExp
  ι₂         : MExp → MExp
  case_of_·_ : MExp → MExp → MExp → MExp
  π₁         : MExp → MExp
  π₂         : MExp → MExp
  Λ          : MExp → MExp
  def_⊢_     : MExp → MExp → MExp

  -- Plus Error marks
  ⟨_⟩⇑ : ℕ → MExp          -- Free variable (unbound)
  _⦅≁_⦆ : MExp → Typ → MExp -- Type inconsistency
  _⦅▸⇒⦆ : MExp → MExp       -- Expected arrow type
  _⦅▸+⦆ : MExp → MExp       -- Expected sum type
  _⦅▸×⦆ : MExp → MExp       -- Expected product type
  _⦅▸∀⦆ : MExp → MExp       -- Expected forall type
  _⦅~⇒⦆ : MExp → MExp       -- Lambda against non-arrow
  _⦅~+⦆ : MExp → MExp       -- Injection against non-sum
  _⦅~×⦆ : MExp → MExp       -- Pair against non-product
  ⦅case_of_·_≁_,_⦆ : MExp → MExp → MExp → Typ → Typ → MExp -- Inconsistent branches

infixr 5  λ:_⇒_
infixr 5  λ⇒_
infixr 5  def_⊢_
infixl 22 _∘_
infixl 22 _<_>
infixl 23 _&_
