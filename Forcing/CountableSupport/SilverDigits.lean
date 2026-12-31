import SilverToggle
import BinaryCone

/-! Silver uniformity supplies both parities on every sufficiently high level. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

variable (M : Structure.{u}) in
private set_predicate Change_d / change_m (t i a j x) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,j) → Formula.satisfies_extensionalEq_iff_eq(x,a)) ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → entry_sat_l(j,x,t))⟫

/-- Insert a digit witnessed anywhere on the same Silver level.
All other entries are taken from one fixed length-k word. -/
theoremₛ change_digit (hw : M.IsOmega w) (pos : poset) (hp : M.mem p A)
    (ht : M.mem t p) (hk : M.mem k w) (fn : M.IsSetFunctionFromTo pairs t k B)
    (ik : M.mem i k) (ha : M.mem a B) (hu : M.mem u p) (ia : Entry_d M i a u) :
    ∃ s, M.mem s p ∧ M.IsSetFunctionFromTo pairs s k B ∧ Entry_d M i a s ∧
      ∀ j x, i ≠ j → Entry_d M j x t → Entry_d M j x s := by
  let ρ := (((Definable.nilEnv w).push t).push i).push a
  let φ : BinarySchema 3 := {
    code := closedₛ change_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j x : φ.denote ρ j x ↔ Change_d M t i a j x :=
    readₛ change_sat_l M Z.1 ((ρ.push j).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨s,fs,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := k) (Y := B) (by
    intro j hj
    by_cases eq : i = j
    · exact ⟨a,ha,(rel j a).mpr ⟨fun _ => rfl,fun ne => (ne eq).elim⟩⟩
    obtain_dep ⟨x,hx,jx⟩ := fn.2.2 j hj
    exact ⟨x,hx,(rel j x).mpr ⟨fun e => (eq e).elim,fun _ => jx⟩⟩)
  obtain ⟨tree,un⟩ := (pos.cond p).mp hp
  have hs : M.mem s p := by
    apply from_digits Z hw tree (un rfl) ((tree.2.1 s).mpr ⟨k,hk,fs⟩)
    intro j x jx
    obtain ⟨eq,other⟩ := (rel j x).mp (read j x jx)
    by_cases same : i = j
    · subst j
      exact ⟨u,hu,(eq rfl).symm ▸ ia⟩
    exact ⟨t,ht,other same⟩
  obtain_dep ⟨v,_,iv⟩ := fs.2.2 i ik
  refine ⟨s,hs,fs,((rel i v).mp (read i v iv)).1 rfl ▸ iv,?_⟩
  intro j x ne jx
  obtain_dep ⟨y,_,jy⟩ := fs.2.2 j (fn.input_mem_of_pairMember jx)
  exact fn.1.2 j y x (((rel j y).mp (read j y jy)).2 ne) jx ▸ jy

/-- One free coordinate suffices to prescribe parity at any
later level, even if every intervening coordinate is fixed. -/
theoremₛ both (hw : M.IsOmega w) (pos : poset) (hp : M.mem p A) :
    ∃ i, M.mem i w ∧ ∀ k, M.mem k w → M.mem i k →
      ∃ s t F H, M.mem s p ∧ M.mem t p ∧ M.IsSetFunctionFromTo pairs s k B ∧
        M.IsSetFunctionFromTo pairs t k B ∧ Run_d M w s F ∧ Run_d M w t H ∧
        ¬ (M.mem k F ↔ M.mem k H) := by
  have h := ((pos.cond p).mp hp).1
  obtain_dep ⟨z,one,zero,sz,so⟩ := h.1
  obtain_dep ⟨o,ho,_⟩ := h.2.2.2.1
  obtain_dep ⟨v,hv,_,split⟩ := h.2.2.2.2 o ho
  obtain_dep ⟨i,hi,fv⟩ := (h.2.1 v).mp (h.2.2.1.1 v hv)
  have free a (ha : M.mem a B) : ∃ u, M.mem u p ∧ Entry_d M i a u := by
    obtain_dep ⟨u,hu,_,l,last⟩ := split a ha
    have eq := last.prefix_sequence.length_unique Z.1
      (show M.IsFiniteSequenceOfLength pairs w v i from ⟨hi,length Z hw hi fv⟩)
    subst l
    exact ⟨u,hu,last.last_value⟩
  have hz := (so z).mpr (.inl sz.predecessor_mem)
  obtain_dep ⟨u,hu,iz⟩ := free z hz
  obtain_dep ⟨r,hr,ir⟩ := free one so.predecessor_mem
  refine ⟨i,hi,fun k hk ik => ?_⟩
  obtain_dep ⟨t,ht,len,_⟩ := through Z hw h ho hk
  have ft := (at_length Z hw h.2.1 (h.2.2.1.1 t ht) len).2
  obtain_dep ⟨s,hs,fs,is',left⟩ := change_digit Z hw pos hp ht hk ft ik hz hu iz
  obtain_dep ⟨y,hy,fy,iy,right⟩ := change_digit Z hw pos hp ht hk ft ik so.predecessor_mem hr ir
  obtain_dep ⟨F,sf⟩ := parity Z hw fs
  obtain_dep ⟨H,yh⟩ := parity Z hw fy
  refine ⟨s,y,F,H,hs,hy,fs,fy,sf,yh,fun eq => (compare_runs Z (i := i) hw hk sf yh ?_).mp eq ik⟩
  intro j jk
  by_cases same : i = j
  · subst j
    exact ⟨z,one,is',iy,fun h _ => h.mp zero z sz.predecessor_mem,fun ne => (ne rfl).elim⟩
  obtain_dep ⟨x,_,jx⟩ := ft.2.2 j jk
  exact ⟨x,x,left j x same jx,right j x same jx,fun _ => same,fun _ => Iff.rfl⟩

end Silver
end InfinitaryCombinatorics.CountableSupport
