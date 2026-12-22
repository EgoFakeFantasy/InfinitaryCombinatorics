import Formalizations.UniversalNull.RandomRect
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName

/-! The definition of the full random factor has no ground parameters.
An automorphism moves its names but leaves its interpretation unique. -/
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

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

include Z ord enum onto in
theoremₛ forced_membership (hp : M.mem p B) (ns : Name_d M B s) (na : Name_d M B A)
    (law : ∀ Ω, Generic_d M B R B Ω → Ω p → ∀ x y : (Ext Ω).Domain,
      Qval_d M B R B Ω s x → Qval_d M B R B Ω A y → (Ext Ω).mem x y) :
    Mem_force_d M B R B p s A := by
  let ρ := ord_env_l M s A
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases ns (fun _ => na)
  apply (forces_mem_l (a := 1) Z.1 .newest (.bound 1) ρ p).mp
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  have closed : φ.FreeClosed := ⟨rfl,rfl⟩
  apply forces_countable_l ord zf enum onto φ closed ρ env hp (Insertion.proper Z hp)
  intro Ω gen gp η val
  exact law Ω gen gp (η.bound 0) (η.bound 1) (val 0) (val 1)

include Z ord enum onto in
theoremₛ forced_relation (hp : M.mem p B) (nt : Name_d M B T)
    (ns : Name_d M B s) (nu : Name_d M B u)
    (law : ∀ Ω, Generic_d M B R B Ω → Ω p → ∀ x y z : (Ext Ω).Domain,
      Qval_d M B R B Ω s x → Qval_d M B R B Ω u y → Qval_d M B R B Ω T z →
      Entry_d (Ext Ω) x y z) :
    Rel_force_d M B R B T p s u := by
  let ρ := rel_env_l M T s u
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nu (Fin.cases ns (fun _ => nt))
  apply (force_rel_at_l M Z.1 ρ p (.bound 1) .newest (.bound 2)).mp
  apply forces_countable_l ord zf enum onto (rel_at_m (.bound 1) .newest (.bound 2)) (rel_at_closed_l _ _ _ rfl rfl rfl)
    ρ env hp (Insertion.proper Z hp)
  intro Ω gen gp η val
  exact (rel_at_sat_l (preserves_zfc_l ord Z gen).1 η (.bound 1) .newest (.bound 2)).mpr
    (law Ω gen gp (η.bound 1) (η.bound 0) (η.bound 2) (val 1) (val 0) (val 2))

include Z in
theoremₛ moved_names (aut : Aut_d M B R B g) (names : FactorNames_d M B R A T t)
    (ma : Nmap_d M g A A') (mt : Nmap_d M g T T') (mh : Nmap_d M g t t') :
    FactorNames_d M B R A' T' t' := by
  have valid x y (xy : ent x y g) := (aut.domain x y xy).2
  refine ⟨nmap_name_l M zf valid ma,nmap_name_l M zf valid mt,nmap_name_l M zf valid mh,?_⟩
  intro q hq ne
  obtain_dep ⟨p,pq⟩ := aut.onto q hq
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T Fin.elim0)),fun _ => B⟩
  let η : Env M 3 := ⟨Surface.sp_cons t' (Surface.sp_cons A' (Surface.sp_cons T' Fin.elim0)),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases names.2.2.1 (Fin.cases names.1
    (Fin.cases names.2.1 (fun i => Fin.elim0 i)))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (η.bound i) :=
    Fin.cases mh (Fin.cases ma (Fin.cases mt (fun i => Fin.elim0 i)))
  exact (aut_forces_closed_l zf aut factor.code.erase factor.code.closed ρ η env map pq).mp
    (names.2.2.2 p (aut.domain p q pq).1 (fun e => ne ((aut.zero p q pq).mp e)))

include Z ord in
theoremₛ same_factor (names : FactorNames_d M B R A T t) (other : FactorNames_d M B R A' T' t')
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    {a c d e : (Ext Ω).Domain}
    (va : Qval_d M B R B Ω A a) (vt : Qval_d M B R B Ω T c)
    (va' : Qval_d M B R B Ω A' d) (vt' : Qval_d M B R B Ω T' e) : a = d ∧ c = e := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨_,vh⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨_,vh'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.2.2.1
  have hp := (gen.proper p gp).1
  have eq := factor_unique (preserves_zfc_l ord Z gen)
    (read_random Z ord names gen hp gp va vt vh) (read_random Z ord other gen hp gp va' vt' vh')
  exact ⟨eq.2.1,eq.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
