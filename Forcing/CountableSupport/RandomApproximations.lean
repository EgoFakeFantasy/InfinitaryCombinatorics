import RandomColumn
import HullWindows
import BoundPrediction
import RandomInitial

/-! Finite realization in the internal quotient, with a prescribed dense request. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
section
variable (M : Structure.{u})

set_predicate Initial_d / initial_m (H g n q) in M :=
  ⟪∀ k ∈ n, ∀ v, entry_sat_l(k,v,g) → Bounding.mark_sat_l(H,k,v,q)⟫

set_predicate Slot_d / slot_m (B D V H l i G g r n z) in M :=
  ⟪∃ q ∈ D, RandomTree.tag_sat_l(z,q,H,l) ∧ accepted_sat_l(B,V,G,q) ∧
    entry_sat_l(q,r,V) ∧ (Formula.satisfies_extensionalEq_iff_eq(n,i) →
      Formula.satisfies_extensionalEq_iff_eq(q,r)) ∧ Initial_d(H,g,n,q)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Batch_d / batch_m (w B D V H p l i Y G g F) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
    (∃ W, Formula.satisfies_isFunctionFromTo_iff(F,w,W)) ∧
    ∃ r ∈ D, r ∈ Y ∧ accepted_sat_l(B,V,G,r) ∧ entry_sat_l(r,p,V) ∧
    ∀ n z, entry_sat_l(n,z,F) → slot_sat_l(B,D,V,H,l,i,G,g,r,n,z)⟫

/-- Meet a possibly non-open dense set *after* fixing the digits
below i. Trial i is the common upper bound of all the trials.
This is the condition used at the next fusion move. -/
theoremₛ make_batch (hw : M.IsOmega w) (hi : M.mem i w) (hl : M.mem l w)
    (active : ∀ q, M.mem q A ↔ M.mem q D ∧ Accepted_d M B V G q)
    (tab : Bounding.Table M w A V H)
    (unique : ∀ q, M.mem q A → ∀ k x y, mark H k x q → mark H k y q → x = y)
    (denseY : ∀ q, M.mem q A → ∃ r, M.mem r A ∧ ent r q V ∧ M.mem r Y)
    (hp : M.mem p A) : ∃ g F, Batch_d pairs w B D V H p l i Y G g F := by
  obtain_dep ⟨f,hf,decide⟩ := Bounding.choose_answers Z hw tab hp
  obtain_dep ⟨a,ha,ap,fixA⟩ := decide i hi
  obtain_dep ⟨r,hr,ra,ry⟩ := denseY a ha
  obtain_dep ⟨g,hg,predict⟩ := Bounding.choose_answers Z hw tab hr
  have fixR : Initial_d M H g i r := by
    obtain_dep ⟨q,hq,qr,agree⟩ := predict i hi
    intro k hk v kv
    obtain_dep ⟨u,_,ku⟩ := hf.2.2 k (hg.input_mem_of_pairMember kv)
    have kept := tab.down a r ha hr ra k u (fixA k hk u ku)
    exact unique q hq k u v (tab.down r q hr hq qr k u kept) (agree k hk v kv) ▸ kept
  obtain_dep ⟨Q,unit⟩ := KP.exists_singleton kp H
  obtainₛ U,pr := ⟪D × Q⟫ using pairs
  obtainₛ W,rect := ⟪U × w⟫ using pairs
  have ready n (hn : M.mem n w) : ∃ q, M.mem q A ∧ ent q r V ∧
      (n = i → q = r) ∧ Initial_d M H g n q := by
    by_cases eq : n = i
    · subst n
      exact ⟨r,hr,tab.refl r hr,fun _ => rfl,fixR⟩
    obtain_dep ⟨q,hq,qr,hit⟩ := predict n hn
    exact ⟨q,hq,qr,fun e => (eq e).elim,hit⟩
  let ρ := (((((((((Definable.nilEnv w).push B).push D).push V).push H).push l).push i).push G).push g).push r
  let φ : BinarySchema 9 := {
    code := closedₛ slot_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n z : φ.denote ρ n z ↔ Slot_d M B D V H l i G g r n z :=
    readₛ slot_sat_l M Z.1 ((ρ.push n).push z)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := W) (by
    intro n hn
    obtain_dep ⟨q,hq,qr,eq,hit⟩ := ready n hn
    obtain_dep ⟨z,key⟩ := RandomTree.tag Z q H l
    obtain ⟨qd,acc⟩ := (active q).mp hq
    exact ⟨z,triple_mem Z pr rect qd ((unit H).mpr rfl) hl key,
      (rel n z).mpr ⟨q,qd,key,acc,qr,eq,hit⟩⟩)
  obtain ⟨rd,acc⟩ := (active r).mp hr
  exact ⟨g,F,hg,⟨W,fn⟩,r,rd,ry,acc,tab.trans r a p hr ha hp ra ap,
    fun n z nz => (rel n z).mp (sel n z nz)⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
