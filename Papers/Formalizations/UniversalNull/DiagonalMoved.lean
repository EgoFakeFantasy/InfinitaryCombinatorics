import Formalizations.UniversalNull.DiagonalCompose
import Formalizations.UniversalNull.DiagonalName

/-! Transport the whole forced realization, including the pullback graph.
Movement fixes the checked spatial parameter and moves the carrier name. -/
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

variable {H' : M.Domain}
include Z in
theoremₛ moved_spatial (aut : Aut_d M B R B g) (fixed : ent b b g) (cu : Check_d M b f u)
    (names : FactorNames_d M B R A T t) (named : NamedSpatial_d M B R A T u H)
    (ma : Nmap_d M g A A') (mt : Nmap_d M g T T') (mh : Nmap_d M g H H') :
    NamedSpatial_d M B R A' T' u H' := by
  have valid x y (xy : ent x y g) := (aut.domain x y xy).2
  refine ⟨named.1,nmap_name_l M zf valid mh,?_⟩
  intro q hq ne
  obtain_dep ⟨p,pq⟩ := aut.onto q hq
  let ρ : Env M 4 := ⟨Surface.sp_cons H (Surface.sp_cons u (Surface.sp_cons T
    (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  let η : Env M 4 := ⟨Surface.sp_cons H' (Surface.sp_cons u (Surface.sp_cons T'
    (Surface.sp_cons A' Fin.elim0))),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases named.2.1
    (Fin.cases named.1 (Fin.cases names.2.1 (Fin.cases names.1 (fun i => Fin.elim0 i))))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (η.bound i) := Fin.cases mh
    (Fin.cases (aut_check_fixed_l zf aut fixed cu) (Fin.cases mt (Fin.cases ma (fun i => Fin.elim0 i))))
  exact (aut_forces_closed_l zf aut realization.code.erase realization.code.closed ρ η env map pq).mp
    (named.2.2 p (aut.domain p q pq).1 (fun e => ne ((aut.zero p q pq).mp e)))

include Z in
theoremₛ moved_relation (aut : Aut_d M B R B g) (pq : ent p q g)
    (nh : Name_d M B H) (ns : Name_d M B s) (nu : Name_d M B u)
    (mh : Nmap_d M g H H') (m : Nmap_d M g s v) (k : Nmap_d M g u r)
    (le : Rel_force_d M B R B H p s u) : Rel_force_d M B R B H' q v r := by
  let ρ := rel_env_l M H s u
  let η := rel_env_l M H' v r
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nu (Fin.cases ns (fun _ => nh))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (η.bound i) := Fin.cases k (Fin.cases m (fun _ => mh))
  have same := aut_forces_closed_l zf aut (rel_at_m (.bound 1) .newest (.bound 2))
    (rel_at_closed_l _ _ _ rfl rfl rfl) ρ η env map pq
  exact (force_rel_at_l M Z.1 η q (.bound 1) .newest (.bound 2)).mp
    (same.mp ((force_rel_at_l M Z.1 ρ p (.bound 1) .newest (.bound 2)).mpr le))

include Z ord in
theoremₛ spatial_same (names : FactorNames_d M B R A T t)
    (other : FactorNames_d M B R A' T' t') (named : NamedSpatial_d M B R A' T' u H)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    {a l f' h : (Ext Ω).Domain} (va : Qval_d M B R B Ω A a)
    (vt : Qval_d M B R B Ω T l) (vu : Qval_d M B R B Ω u f') (vh : Qval_d M B R B Ω H h) :
    Realizes_d (pairing (preserves_zfc_l ord Z gen)) a l f' h := by
  obtain_dep ⟨a',va'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.1
  obtain_dep ⟨l',vt'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.2.1
  obtain ⟨rfl,rfl⟩ := same_factor Z ord names other gen va vt va' vt'
  exact spatial_value Z ord named gen va' vt' vu vh

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
