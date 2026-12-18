import MatrixFactorRead

/-! The two-step comparison preserves and reflects the forcing order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

/-- A presentation of two adjacent horizontal steps. The pools
are sets of names, so their inclusion is separate from the
comparison of the two interpreted iterands. -/
structure Square (M : Structure.{u}) (B R D V b A T P S W W' C J C' J' : M.Domain) : Prop where
  lo : order B R B
  hi : order D V D
  sub : Complete_d M B R D V
  left : Two_step_d M B R B b A T W C J
  right : Two_step_d M D V D b P S W' C' J'
  nt : Name_d M B T
  ns : Name_d M D S
  pool : M.MemberSubset W W'
  ext : Extends_d M B D V A T P S

theoremₛ incl_name (sub : M.MemberSubset B D) (ht : Name_d M B t) : Name_d M D t := by
  obtain_dep ⟨X,hx,h⟩ := ht
  refine ⟨X,hx,?_⟩
  intro x xt v vx
  obtain_dep ⟨a,p,key,ha,hp⟩ := h x xt v vx
  exact ⟨a,p,key,ha,sub p hp⟩

include Z in
theoremₛ test_regular (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : order D V D) {law : M.Domain → Prop} (reg : Regular_d M D V D law) (hp : M.mem p D)
    (test : ∀ G, Generic_d M D V D G → G p → ∃ q, G q ∧ law q) : law p := by
  apply reg.2 p hp (nz Z hp)
  intro q qp
  obtain_dep ⟨G,g,gq⟩ := internal_generic_l O enum onto qp.1 qp.2.1
  obtain_dep ⟨a,ga,yes⟩ := test G g (g.upward q p gq hp qp.2.2)
  obtain_dep ⟨r,gr,rq,ra⟩ := g.directed q a gq ga
  have hr := g.proper r gr
  exact ⟨r,⟨hr.1,hr.2,rq⟩,reg.1 a r (g.proper a ga).1 ⟨hr.1,hr.2,ra⟩ yes⟩

variable {W' C' J' : M.Domain}
variable (sq : Square M B R D V b A T P S W W' C J C' J')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
include Z sq

theoremₛ Square.compare (gen : Generic_d M D V D Ω)
    (hp : M.mem p B) (gp : Ω p) (nr : Name_d M B r) (mr : Mem_force_d M B R B p r A)
    (ns : Name_d M B s) (ms : Mem_force_d M B R B p s A) :
    (∃ q, Ω q ∧ Rel_force_d M D V D S q r s) ↔
      ∃ q, (M.mem q B ∧ Ω q) ∧ Rel_force_d M B R B T q r s := by
  obtain_dep ⟨ι,inc⟩ := model Z sq.lo sq.hi sq.sub gen
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := cut)
    (show Name_d M B A from ⟨W,sq.left.root,sq.left.closed⟩)
  obtain_dep ⟨t,vt⟩ := name_value_l (R := R) (z := B) (U := cut) sq.nt
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := cut) nr
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := cut) ns
  obtain_dep ⟨u,vu⟩ := name_value_l (R := V) (z := D) (U := Ω)
    (show Name_d M D P from ⟨W',sq.right.root,sq.right.closed⟩)
  obtain_dep ⟨v,vv⟩ := name_value_l (R := V) (z := D) (U := Ω) sq.ns
  have hx := (qval_mem_forcing_l sq.lo zf inc.generic vx va).mp ⟨p,⟨hp,gp⟩,mr⟩
  have hy := (qval_mem_forcing_l sq.lo zf inc.generic vy va).mp ⟨p,⟨hp,gp⟩,ms⟩
  exact (rel_force_truth_l sq.hi zf gen (inc.names _ _ vx) (inc.names _ _ vy) vv).trans
    (((read_extension Z sq.hi gen sq.ext inc va vt vu vv).2 x hx y hy).trans
      (rel_force_truth_l sq.lo zf inc.generic vx vy vt).symm)

include onto

theoremₛ Square.mem (hp : M.mem p B) (nr : Name_d M B r) (mr : Mem_force_d M B R B p r A) :
    Mem_force_d M D V D p r P := by
  apply test_regular Z enum onto sq.hi (regular_mem_l sq.hi r P) (sq.sub.1 _ hp)
  intro G gen gp
  obtain_dep ⟨ι,inc⟩ := model Z sq.lo sq.hi sq.sub gen
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := fun q => M.mem q B ∧ G q)
    (show Name_d M B A from ⟨W,sq.left.root,sq.left.closed⟩)
  obtain_dep ⟨t,vt⟩ := name_value_l (R := R) (z := B) (U := fun q => M.mem q B ∧ G q) sq.nt
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := fun q => M.mem q B ∧ G q) nr
  obtain_dep ⟨u,vu⟩ := name_value_l (R := V) (z := D) (U := G)
    (show Name_d M D P from ⟨W',sq.right.root,sq.right.closed⟩)
  obtain_dep ⟨v,vv⟩ := name_value_l (R := V) (z := D) (U := G) sq.ns
  have hx := (qval_mem_forcing_l sq.lo zf inc.generic vx va).mp ⟨p,⟨hp,gp⟩,mr⟩
  exact (qval_mem_forcing_l sq.hi zf gen (inc.names _ _ vx) vu).mpr
    ((read_extension Z sq.hi gen sq.ext inc va vt vu vv).1.mem _ hx)

theoremₛ Square.conditions : M.MemberSubset C C' := by
  intro x hx
  obtain_dep ⟨p,r,key,rw,pb,mr⟩ := (sq.left.conditions x).mp hx
  exact (two_step_mem_l sq.right key).mpr ⟨sq.pool r rw,
    ⟨sq.sub.1 _ pb.1,nz Z (sq.sub.1 _ pb.1),(sq.sub.2.1 _ pb.1 _ sq.left.base).mpr pb.2.2⟩,
    sq.mem Z enum onto pb.1 ⟨W,rw,sq.left.closed⟩ mr⟩

theoremₛ Square.relation (hx : M.mem x C) (hy : M.mem y C) : ent x y J' ↔ ent x y J := by
  obtain_dep ⟨p,r,key,rw,pb,mr⟩ := (sq.left.conditions x).mp hx
  obtain_dep ⟨q,s,tag,sw,qb,ms⟩ := (sq.left.conditions y).mp hy
  have nr : Name_d M B r := ⟨W,rw,sq.left.closed⟩
  have ns : Name_d M B s := ⟨W,sw,sq.left.closed⟩
  have mem := sq.conditions Z enum onto
  rw [two_step_le_l sq.right (mem _ hx) (mem _ hy) key tag,two_step_le_l sq.left hx hy key tag]
  have edge := sq.sub.2.1 p pb.1 q qb.1
  constructor
  · rintro ⟨pq,f⟩
    have h : Below_d M B R B p q := ⟨pb.1,pb.2.1,edge.mp pq.2.2⟩
    refine ⟨h,?_⟩
    apply reflect_regular Z enum onto sq.lo sq.hi sq.sub (rel_force_regular_l sq.lo zf sq.nt nr ns) pb.1
    intro G gen gp
    obtain_dep ⟨a,⟨ha,ga⟩,yes⟩ := (sq.compare Z gen pb.1 gp nr mr ns
      ((regular_mem_l sq.lo s A).1 q p qb.1 h ms)).mp ⟨p,gp,f⟩
    exact ⟨a,ha,ga,yes⟩
  rintro ⟨pq,f⟩
  have hp := sq.sub.1 p pb.1
  refine ⟨⟨hp,nz Z hp,edge.mpr pq.2.2⟩,?_⟩
  apply test_regular Z enum onto sq.hi
    (rel_force_regular_l sq.hi zf sq.ns (incl_name sq.sub.1 nr) (incl_name sq.sub.1 ns)) hp
  intro G gen gp
  exact (sq.compare Z gen pb.1 gp nr mr ns
    ((regular_mem_l sq.lo s A).1 q p qb.1 pq ms)).mpr ⟨p,⟨pb.1,gp⟩,f⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
