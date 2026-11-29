-- Dissertation: §4.1 Syntax & Relations, §4.2 Lattice Properties.
-- POPL: §3.1 Syntax & Relations, §3.2 Lattice Properties.
module Core.Typ where
open import Agda.Builtin.FromNat using (Number; fromNat)

open import Core.Typ.Base public hiding (_kind?_; diag; shallow-disequality)
open import Core.Typ.Consistency public
open import Core.Typ.Equality public
open import Core.Typ.Precision public
open import Core.Typ.Lattice public
open import Core.Typ.Properties public
open import Core.Typ.Substitution public
open import Core.Typ.WellFormedness public
open import Core.Typ.Lift public
