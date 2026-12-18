import StemDecision
import TwoSeparative

/-! Decide the stem by reading a finite word in an actual prefix extension. -/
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

variable {φ ψ : BinarySchema 1} {η₀ : Env M 0} {U₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U₀

include Z in
theoremₛ known_iff : Known_d M B R b a x s ↔
    ∃ z, Check_d M b s z ∧ Forces_d M B R B first (((Definable.nilEnv x).push x).push z) a := by
  exact exists_congr fun z => and_congr Iff.rfl
    (forces_env_l Z.1 first first_closed _ _
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) a)

include Z in
theoremₛ known_mono (row : Row_stage_d M α B R b) (nx : Name_d M B x)
    (ha : M.mem a B) (ra : Below_d M B R B r a) (know : Known_d M B R b a x s) :
    Known_d M B R b r x s := by
  obtain_dep ⟨z, cz, force⟩ := (known_iff Z).mp know
  have nz := check_name_l M (check_range_l M zf) row.base cz
  let env := ((Definable.nilEnv x).push x).push z
  have ok (v : Term 2) : Name_d M B (v.eval env) := by
    cases v with
    | free _ => exact nx
    | bound i => exact Fin.cases nz (Fin.cases nx (fun j => Fin.elim0 j)) i
  exact (known_iff Z).mpr ⟨z, cz, (forces_regular_l row.order zf first env ok).1 a r ha ra force⟩

theoremₛ known_value (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U₀)
    (ga : U₀ a) (know : Known_d M B R b a x s) {X Y : (later).Domain}
    (vx : Qval_d M B R B U₀ x X)
    (vy : ∀ z, Check_d M b s z → Qval_d M B R B U₀ z Y) : Label_d (later) X Y := by
  obtain_dep ⟨z, cz, force⟩ := (known_iff Z).mp know
  let env := ((Definable.nilEnv (M := later) X).push X).push Y
  have sat := (forcing_closed_truth_l zf row.order gen first first_closed
    (((Definable.nilEnv x).push x).push z) env
    (Fin.cases (vy z cz) (Fin.cases vx (fun i => Fin.elim0 i)))).mp ⟨a,ga,force⟩
  exact (label_sat_l (later) (extension_ext_l row.order zf gen) env (.bound 1) .newest).mp sat

theorem stem_in_prefix
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U₀)
    (gb : U₀ b) (raw : names (Definable.nameSchema (Stem.formula φ ψ)) η₀ B R b A T t)
    {Q J : (later).Domain} (va : Qval_d M B R B U₀ A Q) (vt : Qval_d M B R B U₀ T J)
    {o} (ho : (later).IsOmega o) :
    ∃ S, Stem.Order_d φ ψ (pairing (preserves_zfc_l row.order Z gen)) o Q J S := by
  obtain_dep ⟨_, _, nt, _, _, _, _, _, force⟩ :=
    (Definable.decode Z (Stem.formula φ ψ) η₀ B R b A T t).mp raw
  obtain_dep ⟨s, vs⟩ := name_value_l (R := R) (z := B) (U := U₀) nt
  let η := (((Definable.nilEnv (M := later) Q).push J).push Q).push s
  have sat := (forcing_closed_truth_l zf row.order gen (Stem.formula φ ψ).code.erase
    (Stem.formula φ ψ).code.closed ((((Definable.nilEnv B).push T).push A).push t) η
    (Fin.cases vs (Fin.cases va (Fin.cases vt (fun i => Fin.elim0 i))))).mp
    ⟨b, gb, force b row.base (gen.proper b gb).2⟩
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨a, ha, pos⟩ := (Stem.formula_iff ez φ ψ η).mp sat
  have eq := ez.1.eq_of_same_members a o (fun i => ⟨ha.2 _ ho.1 i, ho.2 _ ha.1 i⟩)
  subst a
  exact ⟨s, pos⟩


theoremₛ decide_stem (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (free : Stem.FreeSide.{u} φ) (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (row : Row_stage_d M α B R b)
    (raw : names (Definable.nameSchema (Stem.formula φ ψ)) η₀ B R b A T t)
    (ha : M.mem a B) (nx : Name_d M B x) (mem : Mem_force_d M B R B a x A) :
    ∃ r, Below_d M B R B r a ∧ ∃ s, M.mem s S ∧ Known_d M B R b r x s := by
  have nz : a ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ ha)
  obtain_dep ⟨U, gen, ga⟩ := internal_generic_l row.order enum onto ha nz
  have gb := gen.upward a b ga row.base (row.top a ha)
  let N := extension_l M zf B R B U
  have ez := preserves_zfc_l row.order Z gen
  have zn := ZFC.models_zf_l ez
  obtain_dep ⟨e, check, full, inj⟩ := check_map_l row.order zf gen gb
  have nat := image_omega_l (hEN := zn.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zn) T (e w))
  have seqs := image_fseq_l zf zn e inj full hw nat words
  obtain_dep ⟨nt, na, _⟩ := (Definable.decode Z (Stem.formula φ ψ) η₀ B R b A T t).mp raw
  obtain_dep ⟨Q,vq⟩ := name_value_l (R := R) (z := B) (U := U) na
  obtain_dep ⟨J,vj⟩ := name_value_l (R := R) (z := B) (U := U) nt
  obtain_dep ⟨X,vx⟩ := name_value_l (R := R) (z := B) (U := U) nx
  obtain_dep ⟨_,_,_,read,_⟩ := stem_in_prefix Z row gen gb raw vq vj nat
  obtain_dep ⟨_,u,F',key,test⟩ := (read _).mp
    ((qval_mem_forcing_l row.order zf gen vx vq).mp ⟨a,ga,mem⟩)
  obtain_dep ⟨s,hs,eq⟩ := (full S u).mp ((seqs u).mpr (free N ez _ nat u F' test).1)
  subst u
  obtain_dep ⟨z,cz,_,_⟩ := zf_check_l M zf row.base s
  let env := ((Definable.nilEnv (M := N) X).push X).push (e s)
  have sat : Formula.satisfies env first :=
    (label_sat_l N ez.1 env (.bound 1) .newest).mpr ⟨F',key⟩
  obtain_dep ⟨d,gd,force⟩ := (forcing_closed_truth_l zf row.order gen first first_closed
    (((Definable.nilEnv x).push x).push z) env
    (Fin.cases (check s z cz) (Fin.cases vx (fun i => Fin.elim0 i)))).mpr sat
  obtain_dep ⟨r,gr,ra,rd⟩ := gen.directed a d ga gd
  obtain ⟨hr, ne⟩ := gen.proper r gr
  exact ⟨r, ⟨hr,ne,ra⟩, s, hs, known_mono Z row nx (gen.proper d gd).1 ⟨hr,ne,rd⟩
    ((known_iff Z).mpr ⟨z,cz,force⟩)⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
