import QuotientGeneric
import QuotientDenial

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Continue_d / continue_m (ω A B D V H G y) in M using I :=
  ⟪pBase_sat_l(ω, A) → ∀ p X, kpair_sat_l(y, p, X) →
    ∀ n ∈ ω, ∃ q ∈ D, accepted_sat_l(B, V, G, q) ∧
      entry_sat_l(q, p, V) ∧ ∀ i ∈ n, i ∈ X → entry_sat_l(i, q, H)⟫

noncomputable def continueFormula : Formula 1 8 :=
  continue_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theorem continue_closed : continueFormula.FreeClosed :=
  continue_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

variable {ω A α B R b D V H p X y : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Internalize a possible continuation. The implication allows the
next row to use preservation as an induction hypothesis. -/
theorem continue_iff (row : Row_stage_d M α B R b) (_gen : Generic_d M B R B U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (pair : (pairs).Codes y p X) :
    Continue_d (pairing ez) (e ω) (e A) (e B) (e D) (e V) (e H) G (e y) ↔
      (Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U →
        Possible M ω B D V H p X U) := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  have ep := image_kpair_l e full pair
  constructor
  · rintro h ⟨_, f, cf, kept⟩ n hn
    have eq : f = e := by
      funext x
      obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base x
      exact qval_unique_l (cf x a ca) (chk x a ca)
    subst f
    obtain_dep ⟨z, hz, active, zp, hit⟩ := h kept _ _ ep _ (mem.mpr hn)
    obtain ⟨q, hq, rfl⟩ := (full D z).mp hz
    refine ⟨q, ⟨hq, ?_⟩, (edge q p V).mpr zp, fun i hi ix =>
      (edge i q H).mpr (hit _ (mem.mpr hi) (mem.mpr ix))⟩
    intro x hx qx
    obtain ⟨a, ha, eq'⟩ := (filter _).mp (active _ (mem.mpr hx) ((edge q x V).mp qx))
    exact inj eq' ▸ ha
  intro h kept s W sw z hz
  obtain ⟨rfl, rfl⟩ := kpair_injective_l (later) sw ep
  obtain ⟨n, hn, rfl⟩ := (full ω z).mp hz
  obtain_dep ⟨q, hq, qp, hit⟩ := h ⟨ez, e, chk, kept⟩ n hn
  refine ⟨e q, mem.mpr hq.1, ?_, (edge q p V).mp qp, ?_⟩
  · intro a ha qa
    obtain ⟨x, hx, rfl⟩ := (full B a).mp ha
    exact (filter _).mpr ⟨x, hq.2 x hx ((edge q x V).mpr qa), rfl⟩
  intro a ha ax
  obtain ⟨i, hi, rfl⟩ := (full n a).mp ha
  exact (edge i q H).mp (hit i hi (mem.mp ax))

theorem continue_truth (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    {w a c d v h t z} (cw : Check_d M b ω w) (ca : Check_d M b A a)
    (cc : Check_d M b B c) (cd : Check_d M b D d) (cv : Check_d M b V v)
    (ch : Check_d M b H h) (gt : Gname_d (M := M) B b t)
    (pair : (pairs).Codes y p X) (cy : Check_d M b y z) :
    (∃ s, U s ∧ Forces_d M B R B continueFormula (denialEnv w a c d v h t z) s) ↔
      (Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U →
        Possible M ω B D V H p X U) := by
  obtain_dep ⟨s, gs⟩ := gen.inhabited
  have gb := gen.upward s b gs row.base (row.top s (gen.proper s gs).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨G, gv⟩ := name_value_l (R := R) (z := B) (U := U) gt.1
  have filter := gname_value_l zf row.order gen gt gv e chk
  have ez := preserves_zfc_l row.order Z gen
  let η : Env (later) 8 := denialEnv (e ω) (e A) (e B) (e D) (e V) (e H) G (e y)
  have val : Env_val_d zf (denialEnv w a c d v h t z) η := by
    intro x
    cases x with
    | free => exact chk ω w cw
    | bound j => exact Fin.cases (chk y z cy) (Fin.cases gv (Fin.cases (chk H h ch)
        (Fin.cases (chk V v cv) (Fin.cases (chk D d cd) (Fin.cases (chk B c cc)
          (Fin.cases (chk A a ca) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i)))))))) j
  exact (forcing_truth_l row.order zf gen continueFormula continue_closed _ η val).trans
    ((continue_sat_l (pairing ez) ez.1 η
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans
      (continue_iff Z row gen ez e chk full inj filter pair))

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
