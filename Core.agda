-- Dissertation: §4 The Core Calculus.
-- POPL: §3 The Core Calculus.
module Core where

  open import Core.Instances public
  open import Core.Typ public
  open import Core.Exp public
  open import Core.Assms public renaming (□ to □Assm)
  open import Core.Ctx public renaming (□ to □Ctx)
