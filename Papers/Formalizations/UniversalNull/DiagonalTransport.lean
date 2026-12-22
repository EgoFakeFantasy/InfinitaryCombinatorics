import Formalizations.UniversalNull.DiagonalTruth

/-! Preservation of membership and order for the freshly recomputed
random factor. This does not require a name pool fixed pointwise by the action. -/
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

variable (names : FactorNames_d M B R A T t) (aut : Aut_d M B R B g)
include Z enum onto ord names

theoremₛ change_carrier (other : FactorNames_d M B R A' T' t')
    (hp : M.mem p B) (ns : Name_d M B s) (mem : Mem_force_d M B R B p s A) :
    Mem_force_d M B R B p s A' := by
  apply forced_membership Z enum onto ord hp ns other.1
  intro Ω gen gp x y vx vy
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨_,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨_,vt'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.2.1
  have eq := (same_factor Z ord names other gen va vt vy vt').1
  exact eq ▸ (qval_mem_forcing_l ord zf gen vx va).mp ⟨p,gp,mem⟩

theoremₛ change_order (other : FactorNames_d M B R A' T' t')
    (hp : M.mem p B) (ns : Name_d M B s) (nu : Name_d M B u) (le : Rel_force_d M B R B T p s u) :
    Rel_force_d M B R B T' p s u := by
  apply forced_relation Z enum onto ord hp other.2.1 ns nu
  intro Ω gen gp x y z vx vy vz
  obtain_dep ⟨_,va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨_,va'⟩ := name_value_l (R := R) (z := B) (U := Ω) other.1
  obtain_dep ⟨a,vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  have eq := (same_factor Z ord names other gen va vt va' vz).2
  exact eq ▸ (rel_force_truth_l ord zf gen vx vy vt).mp ⟨p,gp,le⟩

include aut

theoremₛ move_member (pq : ent p q g) (ns : Name_d M B s) (m : Nmap_d M g s v) :
    Mem_force_d M B R B p s A ↔ Mem_force_d M B R B q v A := by
  obtain_dep ⟨a,ma⟩ := nmap_exists_l M zf g A
  obtain_dep ⟨r,mr⟩ := nmap_exists_l M zf g T
  obtain_dep ⟨h,mh⟩ := nmap_exists_l M zf g t
  have other := moved_names Z aut names ma mr mh
  have nv := nmap_name_l M zf (fun x y e => (aut.domain x y e).2) m
  have hq := (aut.domain p q pq).2
  exact (aut_mem_force_l zf aut ns names.1 m ma pq).trans
    ⟨change_carrier Z enum onto ord other names hq nv,
      change_carrier Z enum onto ord names other hq nv⟩

theoremₛ move_order (pq : ent p q g) (ns : Name_d M B s) (nu : Name_d M B u)
    (m : Nmap_d M g s v) (k : Nmap_d M g u r) :
    Rel_force_d M B R B T p s u ↔ Rel_force_d M B R B T q v r := by
  obtain_dep ⟨a,ma⟩ := nmap_exists_l M zf g A
  obtain_dep ⟨d,md⟩ := nmap_exists_l M zf g T
  obtain_dep ⟨h,mh⟩ := nmap_exists_l M zf g t
  have other := moved_names Z aut names ma md mh
  have valid x y (xy : ent x y g) := (aut.domain x y xy).2
  have nv := nmap_name_l M zf valid m
  have nr := nmap_name_l M zf valid k
  have hq := (aut.domain p q pq).2
  let ρ := rel_env_l M T s u
  let η := rel_env_l M d v r
  have env : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nu (Fin.cases ns (fun _ => names.2.1))
  have map : ∀ i, Nmap_d M g (ρ.bound i) (η.bound i) := Fin.cases k (Fin.cases m (fun _ => md))
  have same := aut_forces_closed_l zf aut (rel_at_m (.bound 1) .newest (.bound 2))
    (rel_at_closed_l _ _ _ rfl rfl rfl) ρ η env map pq
  have moved : Rel_force_d M B R B T p s u ↔ Rel_force_d M B R B d q v r :=
    (force_rel_at_l M Z.1 ρ p (.bound 1) .newest (.bound 2)).symm.trans
      (same.trans (force_rel_at_l M Z.1 η q (.bound 1) .newest (.bound 2)))
  exact moved.trans ⟨change_order Z enum onto ord other names hq nv nr,
    change_order Z enum onto ord names other hq nv nr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
