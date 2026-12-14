import QuotientSides

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate Denied_d / denied_m (ω A B D V H p G) in M :=
  ⟪∀ X ∈ A, ¬ ∀ n ∈ ω, ∃ q ∈ D, accepted_sat_l(B, V, G, q) ∧
    entry_sat_l(q, p, V) ∧ ∀ i ∈ n, i ∈ X → entry_sat_l(i, q, H)⟫

variable {ω A α B R b D V H p : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

theorem denied_iff (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ y, y ∈ G ↔ ∃ x, U x ∧ e x = y) :
    Denied_d (later) (e ω) (e A) (e B) (e D) (e V) (e H) (e p) G ↔
      ∀ X, M.mem X A → ¬ Possible M ω B D V H p X U := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (extension_ext_l row.order zf gen)
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  constructor
  · intro no X xa h
    apply no _ (mem.mpr xa)
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (full ω y).mp hy
    obtain_dep ⟨q, hq, qp, hit⟩ := h n hn
    refine ⟨e q, mem.mpr hq.1, ?_, (edge q p V).mp qp, ?_⟩
    · intro a ha qa
      obtain ⟨x, hx, rfl⟩ := (full B a).mp ha
      exact (filter _).mpr ⟨x, hq.2 x hx ((edge q x V).mpr qa), rfl⟩
    intro a ha ax
    obtain ⟨i, hi, rfl⟩ := (full n a).mp ha
    exact (edge i q H).mp (hit i hi (mem.mp ax))
  intro no Y ya h
  obtain ⟨X, xa, rfl⟩ := (full A Y).mp ya
  apply no X xa
  intro n hn
  obtain_dep ⟨y, hy, active, yp, hit⟩ := h _ (mem.mpr hn)
  obtain ⟨q, hq, rfl⟩ := (full D y).mp hy
  refine ⟨q, ⟨hq, ?_⟩, (edge q p V).mpr yp, fun i hi ix =>
    (edge i q H).mpr (hit _ (mem.mpr hi) (mem.mpr ix))⟩
  intro x hx qx
  obtain ⟨a, ha, eq⟩ := (filter _).mp (active _ (mem.mpr hx) ((edge q x V).mp qx))
  exact inj eq ▸ ha

noncomputable def denialEnv (w a c d v h r t : M.Domain) : Env M 8 :=
  ((((((((Definable.nilEnv w).push w).push a).push c).push d).push v).push h).push r).push t

noncomputable def denialFormula : Formula 1 8 :=
  denied_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

include Z in
/-- A single ground forcing statement detects failure, uniformly for
all generics at this prefix. The last parameter names the generic. -/
theorem denial_truth (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    {w a c d v h r t} (cw : Check_d M b ω w) (ca : Check_d M b A a)
    (cc : Check_d M b B c) (cd : Check_d M b D d) (cv : Check_d M b V v)
    (ch : Check_d M b H h) (cr : Check_d M b p r) (gt : Gname_d (M := M) B b t) :
    (∃ s, U s ∧ Forces_d M B R B denialFormula (denialEnv w a c d v h r t) s) ↔
      ∀ X, M.mem X A → ¬ Possible M ω B D V H p X U := by
  obtain_dep ⟨s, gs⟩ := gen.inhabited
  have gb := gen.upward s b gs row.base (row.top s (gen.proper s gs).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨G, gv⟩ := name_value_l (R := R) (z := B) (U := U) gt.1
  have filter := gname_value_l zf row.order gen gt gv e chk
  let η : Env (later) 8 := denialEnv (e ω) (e A) (e B) (e D) (e V) (e H) (e p) G
  have val : Env_val_d zf (denialEnv w a c d v h r t) η := by
    intro x
    cases x with
    | free => exact chk ω w cw
    | bound j => exact Fin.cases gv (Fin.cases (chk p r cr) (Fin.cases (chk H h ch)
        (Fin.cases (chk V v cv) (Fin.cases (chk D d cd) (Fin.cases (chk B c cc)
          (Fin.cases (chk A a ca) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i)))))))) j
  have closed : denialFormula.FreeClosed :=
    denied_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  exact (forcing_truth_l row.order zf gen denialFormula closed _ η val).trans
    ((denied_sat_l (later) (extension_ext_l row.order zf gen) η
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans
      (denied_iff Z row gen e full inj filter))

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
