import Formalizations.UniversalNull.Requirements

/-! Recover Boolean identities from generic evaluations. Order reflection
uses enumerability of the ground, while evaluation of an internal supremum
only uses genericity for a single internal dense set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

variable (alg : BooleanZF.Cba_d pairs B S z) (part : PositivePart_d M B S z D V)
  {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
include alg part gen

omit alg in
theoremₛ old_hit {p} (h : Ω p) : M.mem p B ∧ p ≠ z :=
  (part.1 p).mp (gen.proper p h).1

theoremₛ lift_hit {p q} (hp : Ω p) (hq : M.mem q B) (le : ent p q S) : Ω q := by
  have mp := (part.1 p).mp (gen.proper p hp).1
  have dq : M.mem q D := (part.1 q).mpr ⟨hq,fun eq => mp.2
    (alg.order.antisymm p z mp.1 alg.bot_mem (eq ▸ le) (alg.bot_le p mp.1))⟩
  exact gen.upward p q hp dq ((part.2 p q).mpr ⟨(gen.proper p hp).1,dq,le⟩)

theoremₛ hit_meet (hx : M.mem x B) (hy : M.mem y B) (m : BooleanZF.Meet_d pairs B S x y d) :
    Ω d ↔ Ω x ∧ Ω y := by
  obtain ⟨dx,dy⟩ := BooleanZF.meet_bounds_d pairs alg.order m
  refine ⟨fun h => ⟨lift_hit Z alg part gen h hx dx,lift_hit Z alg part gen h hy dy⟩,?_⟩
  rintro ⟨gx,gy⟩
  obtain_dep ⟨r,gr,rx,ry⟩ := gen.directed x y gx gy
  exact lift_hit Z alg part gen gr m.1 ((m.2 r (old_hit part gen gr).1).mpr
    ⟨((part.2 r x).mp rx).2.2,((part.2 r y).mp ry).2.2⟩)

theoremₛ hit_neg (hx : M.mem x B) (n : BooleanZF.Imp_d pairs B S x z y) :
    Ω y ↔ ¬ Ω x := by
  constructor
  · intro gy gx
    obtain_dep ⟨r,gr,rx,ry⟩ := gen.directed x y gx gy
    have h := old_hit part gen gr
    exact h.2 (alg.toBoolean_d.disjoint_l pairs hx h.1 n
      ((part.2 r x).mp rx).2.2 ((part.2 r y).mp ry).2.2)
  intro no
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtainₛ H,cut := ⟪r ∈ D | entry_sat_l(r,x,S) ∨ entry_sat_l(r,y,S)⟫
  obtain_dep ⟨r,gr,hr⟩ := gen.meets p gp H (by
    intro q hq
    have qb := ((part.1 q).mp hq.1).1
    obtain_dep ⟨m,meet⟩ := alg.meet q x qb hx
    by_cases eq : m = z
    · have qy := (n.adjoint_l pairs alg.order qb meet).mpr (eq ▸ alg.order.refl z alg.bot_mem)
      exact ⟨q,⟨hq.1,hq.2.1,(part.2 q q).mpr ⟨hq.1,hq.1,alg.order.refl q qb⟩⟩,(cut q).mpr ⟨hq.1,.inr qy⟩⟩
    have md := (part.1 m).mpr ⟨meet.1,eq⟩
    obtain ⟨mq,mx⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
    exact ⟨m,⟨md,fun e => KP.mem_irrefl_d (ZF.modelsKP zf) D (e ▸ md),
      (part.2 m q).mpr ⟨md,hq.1,mq⟩⟩,
      (cut m).mpr ⟨md,.inl mx⟩⟩)
  rcases ((cut r).mp hr).2 with rx | ry
  · exact (no (lift_hit Z alg part gen gr hx rx)).elim
  exact lift_hit Z alg part gen gr n.1 ry

theoremₛ hit_join {W} (sub : M.MemberSubset W B) (join : BooleanZF.Bsup_d pairs B S W x) :
    Ω x ↔ ∃ p, Ω p ∧ M.mem p W := by
  refine ⟨?_,fun ⟨p,gp,hp⟩ => lift_hit Z alg part gen gp join.1 (join.2.1 p hp)⟩
  intro gx
  obtainₛ H,cut := ⟪d ∈ D | ∃ p ∈ W, entry_sat_l(d,p,S)⟫
  obtain_dep ⟨d,gd,hd⟩ := gen.meets x gx H (by
    intro q hq
    obtain ⟨qb,qn⟩ := (part.1 q).mp hq.1
    have qx := ((part.2 q x).mp hq.2.2).2.2
    obtain_dep ⟨n,neg⟩ := alg.imp q z qb alg.bot_mem
    have good : ∃ p, M.mem p W ∧ ¬ ent p n S := by
      apply Classical.byContradiction
      intro no
      have xn := join.2.2 n neg.1 fun p hp => Classical.byContradiction fun h => no ⟨p,hp,h⟩
      exact qn (alg.toBoolean_d.disjoint_l pairs qb qb neg (alg.order.refl q qb)
        (alg.order.trans q x n qb join.1 neg.1 qx xn))
    obtain_dep ⟨p,hp,bad⟩ := good
    obtain_dep ⟨m,meet⟩ := alg.meet p q (sub p hp) qb
    have nz : m ≠ z := fun eq => bad ((neg.adjoint_l pairs alg.order (sub p hp) meet).mpr
      (eq ▸ alg.order.refl z alg.bot_mem))
    have md := (part.1 m).mpr ⟨meet.1,nz⟩
    obtain ⟨mp,mq⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
    exact ⟨m,⟨md,fun e => KP.mem_irrefl_d (ZF.modelsKP zf) D (e ▸ md),
      (part.2 m q).mpr ⟨md,hq.1,mq⟩⟩,
      (cut m).mpr ⟨md,p,hp,mp⟩⟩)
  obtain_dep ⟨_,p,hp,dp⟩ := (cut d).mp hd
  exact ⟨p,lift_hit Z alg part gen gd (sub p hp) dp,hp⟩

omit gen in
theoremₛ reflect_order (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hx : M.mem x B) (hy : M.mem y B)
    (law : ∀ Ω, Generic_d M D V D Ω → Ω x → Ω y) : ent x y S := by
  obtain_dep ⟨n,neg⟩ := alg.imp y z hy alg.bot_mem
  obtain_dep ⟨m,meet⟩ := alg.meet x n hx neg.1
  apply (alg.toBoolean_d.neg_test_l pairs hx hy neg meet).mpr
  apply Classical.byContradiction
  intro nz
  have md := (part.1 m).mpr ⟨meet.1,nz⟩
  have O := part_order Z alg (U := B) (fun _ h => h) part
  obtain_dep ⟨Ω,gen,gm⟩ := internal_generic_l O enum onto md
    (fun e => KP.mem_irrefl_d (ZF.modelsKP zf) D (e ▸ md))
  obtain ⟨gx,gn⟩ := (hit_meet Z alg part gen hx neg.1 meet).mp gm
  exact (hit_neg Z alg part gen hy neg).mp gn (law Ω gen gx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
