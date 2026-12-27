import Formalizations.CHBracket.ThreeColors
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Ord.Recursion

/-!
# The greedy predecessor set inside a model of ZF

For a fixed terminal vertex, accept an earlier vertex exactly when
it reproduces all the colours already seen towards the terminal.
Recursion and separation take place inside the model, even if its
ordinals are externally ill-founded.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Follows_d / follows_m (w R j i b) in M using I :=
  ⟪∀ n ∈ w, edge_sat_l(R,j,b,n) → edge_sat_l(R,j,i,n)⟫

set_predicate History_d / history_m (w R b H) in M using I :=
  ⟪H ⊆ b ∧ ∀ i ∈ b, i ∈ H ↔ ∀ j ∈ i, j ∈ H → follows_sat_l(w,R,j,i,b)⟫

set_predicate Accept_d / accept_m (w R b u s i) in M using I :=
  ⟪∀ j ∈ i, Formula.satisfies_orderedPairMem_iff(j,u,s) → follows_sat_l(w,R,j,i,b)⟫

set_predicate Rule_d / rule_m (w R b u v s z) in M using I :=
  ⟪z ∈ w ∧ ∃ i, Formula.satisfies_isDomain_iff(i,s) ∧
    ((accept_sat_l(w,R,b,u,s,i) ∧ Formula.satisfies_extensionalEq_iff_eq(z,u)) ∨
     (¬ accept_sat_l(w,R,b,u,s,i) ∧ Formula.satisfies_extensionalEq_iff_eq(z,v)))⟫

variable {w R b : M.Domain} (zf : M.Models ZF)

include zf in
theorem exists_history (hw : M.IsOmega w) (hb : M.IsOrdinal b) (R : M.Domain) :
    ∃ H, History_d I w R b H := by
  obtain ⟨u,_,hu⟩ := hw.1.1
  obtain ⟨v,hv,hv'⟩ := hw.1.2 _ hu
  have ne : u ≠ v := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) u (e.symm ▸ hv.predecessor_mem)
  let φ : BinarySchema 5 := {code := closedₛ (rule_m (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 5 := ⟨![v,u,b,R,w],fun _ => w⟩
  have sat s z : φ.denote ρ s z ↔ Rule_d I w R b u v s z := by
    rw [BinarySchema.denote_iff]
    unfold φ
    rw [Definitional.ClosedFormula.erase_of_open,rule_sat_l I zf.1]
    rfl
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) b w := by
    intro s ⟨_,i,_,_,hs⟩
    by_cases a : Accept_d I w R b u s i
    · refine ⟨u,(sat s u).mpr ⟨hu,i,hs.2.1,.inl ⟨a,rfl⟩⟩,fun z hz => ?_⟩
      obtain ⟨_,j,d,t⟩ := (sat s z).mp hz
      obtain rfl := d.eq zf.1 hs.2.1
      exact t.elim And.right (fun k => (k.1 a).elim)
    refine ⟨v,(sat s v).mpr ⟨hv',i,hs.2.1,.inr ⟨a,rfl⟩⟩,fun z hz => ?_⟩
    obtain ⟨_,j,d,t⟩ := (sat s z).mp hz
    obtain rfl := d.eq zf.1 hs.2.1
    exact t.elim (fun k => (a k.1).elim) And.right
  obtain ⟨f,hf,ev⟩ := ZF.recursiveSequenceIn_exists zf I ρ φ hb hb (.inl rfl) op
    (fun s z _ h => ((sat s z).mp h).1)
  obtainₛ H, hH := ⟪i ∈ b | ⟨i,u⟩[_] ∈ f⟫ using I
  refine ⟨H,fun i h => ((hH i).mp h).1,fun i hi => ?_⟩
  obtain ⟨z,_,ez⟩ := hf.2.2.2 i hi
  obtain ⟨p,hp,h⟩ := ev i hi z ez
  obtain ⟨_,j,d,t⟩ := (sat p z).mp h
  have ji := d.eq zf.1 (hp.isSetFunctionFromTo hf.2 (hb.transitive i hi)).2.1
  subst j
  constructor
  · intro inH k hk hkH
    have eq := hf.2.1.2 _ _ _ ez ((hH _).mp inH).2
    rcases t with a|a
    · exact a.1 _ hk ((hp.2 _ _).mpr ⟨hk,((hH _).mp hkH).2⟩)
    exact (ne (eq.symm.trans a.2)).elim
  intro prev
  refine (hH i).mpr ⟨hi,?_⟩
  rcases t with a|a
  · exact a.2 ▸ ez
  exact (a.1 fun k hk e => prev _ hk ((hH k).mpr
    ⟨hb.transitive i hi _ hk,((hp.2 _ _).mp e).2⟩)).elim

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
