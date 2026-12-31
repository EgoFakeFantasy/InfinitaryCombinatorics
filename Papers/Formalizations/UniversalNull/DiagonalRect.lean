import Formalizations.UniversalNull.DiagonalTruth
import Formalizations.UniversalNull.RandomRectTruth

/-! Transport a rectangular test through a base automorphism. The moved
factor name need not be literally equal to its original name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

include Z ord enum onto in
theoremₛ rect_at (hp : M.mem p B) (na : Name_d M B A) (nk : Name_d M B k)
    (nu : Name_d M B u) (ns : Name_d M B s) : Rect_d M B R A k u p s ↔
    ∀ Ω, Generic_d M B R B Ω → Ω p → ∀ a i j x : (Ext Ω).Domain, Qval_d M B R B Ω A a →
      Qval_d M B R B Ω k i → Qval_d M B R B Ω u j → Qval_d M B R B Ω s x →
      InsideTree_d (Ext Ω) a i j x := by
  constructor
  · exact fun h _ gen gp _ _ _ _ va vi vj vx =>
      (rect_truth Z ord gen va vi vj vx).mp ⟨p,gp,h⟩
  intro law
  let ρ : Env M 4 := ⟨Surface.sp_cons s (Surface.sp_cons u
    (Surface.sp_cons k (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases ns
    (Fin.cases nu (Fin.cases nk (Fin.cases na (fun i => Fin.elim0 i))))
  apply forces_countable_l ord zf enum onto insideTree.code.erase insideClosed ρ env hp
    (Insertion.proper Z hp)
  intro Ω gen gp ξ val
  exact (insideTree_sat_l (Ext Ω) ξ (.bound 3) (.bound 2) (.bound 1) .newest).mpr
    (law Ω gen gp _ _ _ _ (val 3) (val 2) (val 1) (val 0))

variable (names : FactorNames_d M B R A T t) (aut : Aut_d M B R B g)
include Z ord enum onto names

theoremₛ change_rect (other : FactorNames_d M B R A' T' t') (hp : M.mem p B)
    (nk : Name_d M B k) (nu : Name_d M B u) (ns : Name_d M B s)
    (good : Rect_d M B R A k u p s) : Rect_d M B R A' k u p s := by
  apply (rect_at Z enum onto ord hp other.1 nk nu ns).mpr
  intro Ω gen gp d i j x vd vi vj vx
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨_,vt'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.2.1
  have eq := (same_factor Z ord names other gen va vt vd vt').1
  exact eq ▸ (rect_truth Z ord gen va vi vj vx).mp ⟨p,gp,good⟩

include aut in
theoremₛ move_rect (fixed : ent b b g) (ck : Check_d M b w k) (cu : Check_d M b X u)
    (pq : ent p q g) (ns : Name_d M B s) (sv : Nmap_d M g s v) :
    Rect_d M B R A k u p s ↔ Rect_d M B R A k u q v := by
  obtain_dep ⟨a,ma⟩ := nmap_exists_l M zf g A
  obtain_dep ⟨r,mr⟩ := nmap_exists_l M zf g T
  obtain_dep ⟨h,mh⟩ := nmap_exists_l M zf g t
  have other := moved_names Z aut names ma mr mh
  have nv := nmap_name_l M zf (fun x y e => (aut.domain x y e).2) sv
  have hq := (aut.domain p q pq).2
  have hb := (aut.domain b b fixed).1
  have nk := check_name_l M (check_range_l M zf) hb ck
  have nu := check_name_l M (check_range_l M zf) hb cu
  let ρ : Env M 4 := ⟨Surface.sp_cons s (Surface.sp_cons u
    (Surface.sp_cons k (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  let ξ : Env M 4 := ⟨Surface.sp_cons v (Surface.sp_cons u
    (Surface.sp_cons k (Surface.sp_cons a Fin.elim0))),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases ns
    (Fin.cases nu (Fin.cases nk (Fin.cases names.1 (fun i => Fin.elim0 i))))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (ξ.bound i) := Fin.cases sv
    (Fin.cases (aut_check_fixed_l zf aut fixed cu) (Fin.cases (aut_check_fixed_l zf aut fixed ck)
      (Fin.cases ma (fun i => Fin.elim0 i))))
  exact (aut_forces_closed_l zf aut insideTree.code.erase insideClosed ρ ξ env map pq).trans
    ⟨change_rect Z enum onto ord other names hq nk nu nv,
     change_rect Z enum onto ord names other hq nk nu nv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
