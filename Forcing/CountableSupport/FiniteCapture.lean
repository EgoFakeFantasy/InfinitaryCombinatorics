import BoundReading
import BinaryProper
import RequestGraph

/-! Finite predense capture implies bounding. All dense sets and candidate lists are internal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open YesMetaZFC.SetTheory.Descriptive

/-- One strengthening works for all dense sets from an internally
countable collection. There is no uniform bound on the finite sizes. -/
def FiniteCapture (I : kpair_convention_l.Interpretation M) (ω D V : M.Domain) : Prop :=
  ∀ p, M.mem p D → ∀ A, M.CardinalLessOrEqual I A ω →
    ∃ q, Below_d M D V D q p ∧ ∀ E, M.mem E A → Dense_set_d M D V D E →
      ∃ Y, Finite_d I ω Y ∧ M.MemberSubset Y E ∧
        ∀ r, Below_d M D V D r q → ∃ d, M.mem d Y ∧ Cmp_d M D V D r d

theoremₛ binary_capture (hw : M.IsOmega ω) {B S silver}
    (pos : BinaryTree.Order pairs ω B S D V silver) : FiniteCapture pairs ω D V := by
  intro p hp A cnt
  obtain_dep ⟨X,un⟩ := KP.exists_unionOfTwo kp D A
  have inc : M.MemberSubset D X := fun x hx => (un x).mpr (.inl hx)
  obtain_dep ⟨C,hc,ready⟩ := BinaryTree.club Z hw pos inc
  obtain_dep ⟨L,ins⟩ := KP.exists_insert kp A p
  obtain_dep ⟨N,hn,sub⟩ := hc.unbounded L (fun x hx =>
    (un x).mpr (((ins x).mp hx).elim Or.inr (fun eq => .inl (eq.symm ▸ hp))))
    (ZF.countable_insert_l pairs zf hw cnt ins)
  obtain_dep ⟨q,hq,meet⟩ := BinaryTree.finite_master Z hw pos (ready N hn)
    (hc.members N hn).2 hp (sub p ((ins p).mpr (.inr rfl)))
  refine ⟨q,hq,?_⟩
  intro E he dense
  obtain_dep ⟨Y,fin,ye,_,hit⟩ := meet E (sub E ((ins E).mpr (.inl he))) dense
  exact ⟨Y,fin,ye,hit⟩

variable (M : Structure.{u}) in
set_predicate Answers_d / answers_m (ω H i q) in M :=
  ⟪∃ x ∈ ω, mark_sat_l(H,i,x,q)⟫

variable (M : Structure.{u}) in
set_predicate Ceiling_d / ceiling_m (D V H q i y) in M :=
  ⟪∀ r ∈ D, entry_sat_l(r,q,V) → ∃ t ∈ D, entry_sat_l(t,r,V) ∧
    ∃ x ∈ y, mark_sat_l(H,i,x,t)⟫

theoremₛ ceiling (hw : M.IsOmega ω) (T : Table M ω D V H) (fin : Finite_d pairs ω Y)
    (answers : ∀ p, M.mem p Y → M.mem p D ∧ Answers_d M ω H i p)
    (predense : ∀ r, Below_d M D V D r q → ∃ d, M.mem d Y ∧ Cmp_d M D V D r d) :
    ∃ y, M.mem y ω ∧ Ceiling_d M D V H q i y := by
  let η := ((Definable.nilEnv H).push H).push i
  let φ : BinarySchema 2 := { code := closedₛ mark_m (.bound 3) (.bound 2) .newest (.bound 1) }
  have read p x : φ.denote η p x ↔ Mark_d M H i x p :=
    readₛ mark_sat_l M Z.1 ((η.push p).push x) (.bound 3) (.bound 2) .newest (.bound 1)
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := Y) (Y := ω) (by
    intro p hp
    obtain_dep ⟨x,hx,m⟩ := (answers p hp).2
    exact ⟨x,hx,(read p x).mpr m⟩)
  obtain_dep ⟨L,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have small : Finite_d pairs ω L := by
    have map : M.IsSetFunctionFromTo pairs F Y L := by
      refine ⟨fn.1,fn.2.1,?_⟩
      intro p hp
      obtain_dep ⟨x,_,px⟩ := fn.2.2 p hp
      exact ⟨x,(ran x).mpr ⟨p,px⟩,px⟩
    apply ZF.finite_image_l pairs zf hw fin map
    intro x hx
    obtain_dep ⟨p,px⟩ := (ran x).mp hx
    exact ⟨p,fn.input_mem_of_pairMember px,px⟩
  obtain_dep ⟨y,hy,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small (by
    intro x hx
    obtain_dep ⟨p,px⟩ := (ran x).mp hx
    exact fn.output_mem_of_pairMember px)
  refine ⟨y,hy,?_⟩
  intro r hr rq
  obtain_dep ⟨p,hp,t,ht,tp⟩ := predense r ⟨hr,fun e => KP.mem_irrefl_d kp D (e ▸ hr),rq⟩
  obtain_dep ⟨x,_,px⟩ := fn.2.2 p hp
  exact ⟨t,ht.1,ht.2.2,x,bound x ((ran x).mpr ⟨p,px⟩),
    T.down p t (answers p hp).1 ht.1 tp i x ((read p x).mp (pick p x px))⟩

theoremₛ bounds (hw : M.IsOmega ω) (capture : FiniteCapture pairs ω D V)
    (space : M.IsFunctionSpace pairs W ω ω) : Bounds M ω W D V := by
  intro H T p hp
  let η := ((Definable.nilEnv H).push ω).push H
  let φ : BinarySchema 2 := { code := closedₛ answers_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i t : φ.denote η i t ↔ Answers_d M ω H i t :=
    readₛ answers_sat_l M Z.1 ((η.push i).push t) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,L,fn,law⟩ := RowQuotient.request_graph Z φ η ω D (Answers_d M ω H) read
  obtain_dep ⟨A,_,count,sets⟩ := small_witnesses Z hw
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) fn.2.2
  obtain_dep ⟨q,hq,meet⟩ := capture p hp A count
  let ρ := ((((Definable.nilEnv q).push D).push V).push H).push q
  let ψ : BinarySchema 4 := {
    code := closedₛ ceiling_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have cap i y : ψ.denote ρ i y ↔ Ceiling_d M D V H q i y :=
    readₛ ceiling_sat_l M Z.1 ((ρ.push i).push y) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have nz t (ht : M.mem t D) : t ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ ht)
  obtain_dep ⟨g,fg,pick⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := ω) (Y := ω) (by
    intro i hi
    obtain_dep ⟨X,hx,ix⟩ := sets i hi
    have ans := law i X ix
    have dense : Dense_set_d M D V D X := by
      constructor
      · intro d hd
        have dd := ((ans d).mp hd).1
        exact ⟨dd,nz d dd⟩
      intro r hr _
      obtain_dep ⟨t,ht,tr,a⟩ := T.total r hr i hi
      exact ⟨t,⟨ht,nz t ht,tr⟩,(ans t).mpr ⟨ht,a⟩⟩
    obtain_dep ⟨Y,fin,sub,hit⟩ := meet X hx dense
    obtain_dep ⟨y,hy,good⟩ := ceiling Z hw T fin (fun d hd => (ans d).mp (sub d hd)) hit
    exact ⟨y,hy,(cap i y).mpr good⟩)
  refine ⟨q,hq.1,hq.2.2,g,(space g).mpr fg,?_⟩
  intro i hi r hr rq
  obtain_dep ⟨y,_,iy⟩ := fg.2.2 i hi
  obtain_dep ⟨t,ht,tr,x,xy,m⟩ := (cap i y).mp (pick i y iy) r hr rq
  exact ⟨t,ht,tr,x,y,iy,xy,m⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
