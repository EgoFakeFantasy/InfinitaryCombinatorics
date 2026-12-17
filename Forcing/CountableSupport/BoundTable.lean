import PointwiseBounds
import QuotientBits

/-! Names for Baire functions and internal certificates of pointwise bounds. -/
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

variable (M : Structure.{u}) in
set_predicate Mark_d / mark_m (H i x q) in M :=
  ⟪∃ a, kpair_sat_l(a,i,x) ∧ entry_sat_l(a,q,H)⟫

variable (M : Structure.{u}) in
set_predicate Capped_d / capped_m (H i q g) in M :=
  ⟪∃ x y, entry_sat_l(i,y,g) ∧ x ∈ y ∧ mark_sat_l(H,i,x,q)⟫

variable (M : Structure.{u}) in
set_predicate Hit_d / hit_m (H k q g) in M :=
  ⟪∀ i ∈ k, capped_sat_l(H,i,q,g)⟫

variable (M : Structure.{u}) in
set_predicate Controls_d / controls_m (ω D V H g q) in M :=
  ⟪∀ i ∈ ω, ∀ r ∈ D, entry_sat_l(r,q,V) →
    ∃ t ∈ D, entry_sat_l(t,r,V) ∧ capped_sat_l(H,i,t,g)⟫

/-- A total monotone table can have several answers at a condition.
Only the interpretation of a function name in the actual generic
requires uniqueness. The order need only be a preorder on D. -/
structure Table (M : Structure.{u}) (ω D V H : M.Domain) : Prop where
  refl : ∀ p, M.mem p D → Entry_d M p p V
  trans : ∀ p q r, M.mem p D → M.mem q D → M.mem r D →
    Entry_d M p q V → Entry_d M q r V → Entry_d M p r V
  down : ∀ p q, M.mem p D → M.mem q D → Entry_d M q p V →
    ∀ i x, Mark_d M H i x p → Mark_d M H i x q
  total : ∀ p, M.mem p D → ∀ i, M.mem i ω →
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ ∃ x, M.mem x ω ∧ Mark_d M H i x q

def Bounds (M : Structure.{u}) (ω W D V : M.Domain) : Prop :=
  ∀ H, Table M ω D V H → ∀ p, M.mem p D →
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ ∃ g, M.mem g W ∧ Controls_d M ω D V H g q

theorem Table.hit (T : Table M ω D V H) (hp : M.mem p D) (hq : M.mem q D)
    (qp : Entry_d M q p V) (hit : Hit_d M H k p g) : Hit_d M H k q g := by
  intro i hi
  obtain_dep ⟨x,y,iy,xy,m⟩ := hit i hi
  exact ⟨x,y,iy,xy,T.down p q hp hq qp i x m⟩

theorem hit_lt (hw : M.IsOmega ω)
    (fg : M.IsSetFunctionFromTo pairs g ω ω) (fh : M.IsSetFunctionFromTo pairs h ω ω)
    (lt : Lt_d M g h) (hit : Hit_d M H k p g) : Hit_d M H k p h := by
  intro i hi
  obtain_dep ⟨x,y,iy,xy,m⟩ := hit i hi
  obtain_dep ⟨z,hz,iz⟩ := fh.2.2 i (fg.input_mem_of_pairMember iy)
  exact ⟨x,z,iz,((hw.isOrdinal kp).mem hz).transitive y (lt i y z iy iz) x xy,m⟩

variable (M : Structure.{u}) in
set_predicate NoAnswer_d / noAnswer_m (ω D V J i p) in M :=
  ⟪¬ ∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ x ∈ ω, mark_sat_l(J,i,x,q)⟫

variable (M : Structure.{u}) in
set_predicate Fill_d / fill_m (ω D V J a p) in M :=
  ⟪entry_sat_l(a,p,J) ∨ ∃ i x, kpair_sat_l(a,i,x) ∧ noAnswer_sat_l(ω,D,V,J,i,p)⟫

/-- Read an arbitrary name as a total table. Away from the generics
where it is total, permit all answers at a coordinate once none are
possible. No chosen generic enters the construction of H. -/
theoremₛ name_table (O : Cond_order_d M D V D) (ω b t : M.Domain) :
    ∃ H, Table M ω D V H ∧ ∀ U, Generic_d M D V D U → U b →
      let E := extension_l M zf D V D U
      ∀ (ez : E.Models ZFC) (e : M.Domain → E.Domain),
        (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ f, Qval_d M D V D U t f → E.IsSetFunctionFromTo (pairing ez) f (e ω) (e ω) →
        ∀ q, U q → ∀ i x, Mark_d M H i x q → Entry_d E (e i) (e x) f := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨J,K,bits,meaning⟩ := RowQuotient.name_bits Z O P b t
  let η := ((((Definable.nilEnv J).push ω).push D).push V).push J
  let φ : BinarySchema 4 := {
    code := closedₛ fill_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨H,_,graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ η D P
  have law a p : Entry_d M a p H ↔ M.mem a P ∧ M.mem p D ∧ Fill_d M ω D V J a p :=
    (graph a p).trans (and_congr Iff.rfl (and_congr Iff.rfl (readₛ fill_sat_l M Z.1
      ((η.push a).push p) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)))
  refine ⟨H,⟨O.refl,O.trans,?_,?_⟩,?_⟩
  · rintro p q hp hq qp i x ⟨a,pa,m⟩
    obtain ⟨ap,_,c⟩ := (law a p).mp m
    refine ⟨a,pa,(law a q).mpr ⟨ap,hq,?_⟩⟩
    rcases c with old | ⟨u,v,pair,no⟩
    · exact .inl ((bits.down p q hp hq qp a).1 old)
    refine .inr ⟨u,v,pair,?_⟩
    rintro ⟨r,hr,rq,ans⟩
    exact no ⟨r,hr,O.trans r q p hr hq hp rq qp,ans⟩
  · intro p hp i hi
    by_cases no : NoAnswer_d M ω D V J i p
    · obtain_dep ⟨a,pa⟩ := (pairs).total i i
      exact ⟨p,hp,O.refl p hp,i,hi,a,pa,(law a p).mpr
        ⟨(prod a).mpr ⟨i,hi,i,hi,pa⟩,hp,.inr ⟨i,i,pa,no⟩⟩⟩
    obtain_dep ⟨q,hq,qp,x,hx,a,pa,old⟩ := Classical.byContradiction no
    exact ⟨q,hq,qp,x,hx,a,pa,(law a q).mpr ⟨(prod a).mpr ⟨i,hi,x,hx,pa⟩,hq,.inl old⟩⟩
  rintro U gen ub E ez e chk all inj f val hf q uq i x ⟨a,pa,hit⟩
  have read := meaning U gen ub e chk f val
  obtain ⟨ap,_,c⟩ := (law a q).mp hit
  rcases c with old | ⟨u,v,pair,no⟩
  · exact ⟨e a,image_kpair_l e all pa,(read a ap).1.mpr ⟨q,uq,old⟩⟩
  obtain_dep ⟨j,hj,_,_,same⟩ := (prod a).mp ap
  have hu : M.mem u ω := (kpair_injective_l M same pair).1 ▸ hj
  obtain_dep ⟨y,hy,iy⟩ := hf.2.2 (e u) ((image_member_l e inj all).mpr hu)
  obtain ⟨z,hz,rfl⟩ := (all ω y).mp hy
  obtain_dep ⟨c,pc⟩ := (pairs).total u z
  obtain_dep ⟨d,pd,df⟩ := iy
  have eq := kpair_unique_l E ez.1 (image_kpair_l e all pc) pd
  obtain_dep ⟨p,up,old⟩ := (read c ((prod c).mpr ⟨u,hu,z,hz,pc⟩)).1.mp (eq.symm ▸ df)
  obtain_dep ⟨r,ur,rq,rp⟩ := gen.directed q p uq up
  have hr := (gen.proper r ur).1
  exact (no ⟨r,hr,rq,z,hz,c,pc,(bits.down p r (gen.proper p up).1 hr rp c).1 old⟩).elim

end Bounding
end InfinitaryCombinatorics.CountableSupport
