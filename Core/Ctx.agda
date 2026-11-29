-- Dissertation: §4.4 Context Classification, §4.2 Lattice Properties.
-- POPL: §5.1 Context Syntax and Slice Lattice.
module Core.Ctx where

open import Core.Ctx.Base public hiding (_kind?_; diag; shallow-disequality)
open import Core.Ctx.Equality public
open import Core.Ctx.Precision public
open import Core.Ctx.Lattice public
open import Core.Ctx.Lift public
