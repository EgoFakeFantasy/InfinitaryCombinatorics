import StemReading

/-! Apply the YesMetaZFC maximum principle to a joint lower bound with a specified stem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

private noncomputable def args : Fin 2 → Definitional.Term 6 :=
  Fin.cases (.bound 1) (fun _ => .newest)

noncomputable def joint : UnarySchema 5 := {
  code := closedₛ[by
    refine ⟨rel_at_closed_l _ _ _ rfl rfl rfl,rel_at_closed_l _ _ _ rfl rfl rfl,?_⟩
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed args
      (Fin.cases rfl (fun _ => rfl)) _).mpr first_closed]
    .conj (rel_at_m .newest (.bound 2) (.bound 4))
      (.conj (rel_at_m .newest (.bound 3) (.bound 4)) (first.bind args)) }

noncomputable def jointEnv (A T x y z : M.Domain) : Env M 5 :=
  (((((Definable.nilEnv A).push A).push T).push y).push x).push z

include Z in
theoremₛ joint_read (η : Env M 6) : Formula.satisfies η joint.code.erase ↔
    ent (η.bound 0) (η.bound 2) (η.bound 4) ∧ ent (η.bound 0) (η.bound 3) (η.bound 4) ∧
      Label_d M (η.bound 0) (η.bound 1) := by
  simp only [joint,schema_read,Formula.satisfies_conj_iff,rel_at_sat_l Z.1,Formula.satisfies_bind,
    first,label_sat_l M Z.1]
  exact Iff.rfl

include Z in
theoremₛ joint_forced (cz : Check_d M b s z) (force : Forces_d M B R B joint.code.erase
    ((jointEnv A T x y z).push v) r) :
    Rel_force_d M B R B T r v x ∧ Rel_force_d M B R B T r v y ∧ Known_d M B R b r v s := by
  let η := (jointEnv A T x y z).push v
  obtain ⟨vx,h⟩ := (forces_conj_l _ _ η r).mp force
  obtain ⟨vy,vs⟩ := (forces_conj_l _ _ η r).mp h
  refine ⟨(force_rel_at_l M Z.1 η r .newest (.bound 2) (.bound 4)).mp vx,
    (force_rel_at_l M Z.1 η r .newest (.bound 3) (.bound 4)).mp vy,
    (known_iff Z).mpr ⟨z,cz,?_⟩⟩
  have fixed := (forces_bind_l Z.1 first args η r).mp vs
  exact (forces_env_l Z.1 first first_closed _ _
    (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) r).mp fixed

variable {φ ψ : BinarySchema 1} {η₀ : Env M 0}

include Z in
set_option maxHeartbeats 650000 in
/-- The prefix r is fixed before selecting the name. The selected
condition still has the same stem under r. This extra assertion keeps
the whole piece directed, including at the next finite intersection. -/
theoremₛ joint_name (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (free : Stem.FreeSide.{u} φ) (hw : M.IsOmega w)
    (row : Row_stage_d M α B R b)
    (raw : names (Definable.nameSchema (Stem.formula φ ψ)) η₀ B R b A T t)
    (two : Two_step_d M B R B b A T W C H) (pool : Name_pool_d M B A t W)
    (hp : M.mem p C) (hq : M.mem q C) (px : KPair_d M p a x) (qy : KPair_d M q d y)
    (ra : Below_d M B R B r a) (rd : Below_d M B R B r d)
    (kx : Known_d M B R b a x s) (ky : Known_d M B R b d y s) :
    ∃ v u, KPair_d M u r v ∧ M.mem u C ∧ ent u p H ∧ ent u q H ∧ Known_d M B R b r v s := by
  obtain_dep ⟨nt, na, _⟩ := (Definable.decode Z (Stem.formula φ ψ) η₀ B R b A T t).mp raw
  obtain ⟨xw,ab,mx⟩ := (two_step_mem_l two px).mp hp
  obtain ⟨yw,db,my⟩ := (two_step_mem_l two qy).mp hq
  have nx : Name_d M B x := ⟨W,xw,two.closed⟩
  have ny : Name_d M B y := ⟨W,yw,two.closed⟩
  obtain_dep ⟨z,cz,nz,_⟩ := zf_check_l M zf row.base s
  let ρ := jointEnv A T x y z
  have env : ∀ j, Name_d M B (ρ.bound j) :=
    Fin.cases nz (Fin.cases nx (Fin.cases ny (Fin.cases nt (Fin.cases na (fun i => Fin.elim0 i)))))
  let θ : Formula 1 5 :=
    .existsE (.conj (.mem .newest (Definitional.Term.bound (4 : Fin 5)).weaken) joint.code.erase)
  suffices Forces_d M B R B θ ρ r by
    obtain_dep ⟨v,u,_,key,hu,force⟩ := two_step_witness_l row.order Z joint ρ 4 env two pool
      ⟨ra.1,ra.2.1,row.top r ra.1⟩ this
    obtain ⟨vx,vy,kv⟩ := joint_forced Z cz force
    exact ⟨v,u,key,hu,(two_step_le_l two hu hp key px).mpr ⟨ra,vx⟩,
      (two_step_le_l two hu hq key qy).mpr ⟨rd,vy⟩,kv⟩
  apply forces_countable_l row.order zf enum onto θ
    (show θ.FreeClosed from ⟨⟨rfl,rfl⟩,joint.code.closed⟩) ρ env ra.1 ra.2.1
  intro U gen gr η val
  let N := extension_l M zf B R B U
  have ez := preserves_zfc_l row.order Z gen
  have zn := ZFC.models_zf_l ez
  have ga := gen.upward r a gr ab.1 ra.2.2
  have gd := gen.upward r d gr db.1 rd.2.2
  have gb := gen.upward r b gr row.base (row.top r ra.1)
  obtain_dep ⟨e, check, full, inj⟩ := check_map_l row.order zf gen gb
  have nat := image_omega_l (hEN := zn.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zn) T (e w))
  obtain_dep ⟨_,pos⟩ := stem_in_prefix Z row gen gb raw (val 4) (val 3) nat
  have eq : η.bound 0 = e s := qval_unique_l (val 0) (check s z cz)
  have vz (z') (c : Check_d M b s z') : Qval_d M B R B U z' (η.bound 0) :=
    eq.symm ▸ check s z' c
  obtain_dep ⟨_,sx⟩ := known_value Z row gen ga kx (val 1) vz
  obtain_dep ⟨_,sy⟩ := known_value Z row gen gd ky (val 2) vz
  have ix := (qval_mem_forcing_l row.order zf gen (val 1) (val 4)).mp ⟨a,ga,mx⟩
  have iy := (qval_mem_forcing_l row.order zf gen (val 2) (val 4)).mp ⟨d,gd,my⟩
  obtain_dep ⟨l,H',hl,stem,lx,ly⟩ := Stem.merge_stem ez free nat pos ix iy sx sy
  exact (Formula.satisfies_exists_iff _ _).mpr ⟨l,(Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_mem_iff _ _ _).mpr hl,(joint_read ez (η.push l)).mpr ⟨lx,ly,H',stem⟩⟩⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
