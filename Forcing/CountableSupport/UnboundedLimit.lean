import MillerSuccessor
import MillerLimits

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω X b α β B R D V δ F K : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

/-- Eventual domination between old graphs is absolute. Totality in the
smaller model suffices to identify the values used in the larger one. -/
theorem leStar_iff {N : Structure.{u}} (Y : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) {f g}
    (hf : M.IsSetFunctionFromTo pairs f ω ω) (hg : M.IsSetFunctionFromTo pairs g ω ω) :
    LeStar N (j ω) (j f) (j g) ↔ LeStar M ω f g := by
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Y.1
  constructor
  · rintro ⟨n, hn, bound⟩
    obtain ⟨k, hk, rfl⟩ := (full ω n).mp hn
    refine ⟨k, hk, fun i hi ki x y ix iy => ?_⟩
    exact (bound _ (mem.mpr hi) (mem.mpr ki) _ _ ((edge _ _ _).mp ix)
      ((edge _ _ _).mp iy)).imp (fun eq => inj eq) mem.mp
  rintro ⟨n, hn, bound⟩
  refine ⟨j n, mem.mpr hn, fun i hi ni x y ix iy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (full ω i).mp hi
  obtain_dep ⟨a, _, ka⟩ := hf.2.2 k hk
  obtain_dep ⟨c, _, kc⟩ := hg.2.2 k hk
  have hF : N.IsSetFunctionFromTo (pairing Y) (j f) (j ω) (j ω) := image_function_l j inj full hf
  have hG : N.IsSetFunctionFromTo (pairing Y) (j g) (j ω) (j ω) := image_function_l j inj full hg
  rw [hF.1.2 _ _ _ ix ((edge _ _ _).mp ka), hG.1.2 _ _ _ iy ((edge _ _ _).mp kc)]
  exact (bound k hk (mem.mp ni) a c ka kc).imp (congrArg j) mem.mpr

theorem unbounded_at_iff (base : M.mem b D) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    UnboundedAt Z ω X b D V U ↔ UnboundedFamily (pairing ez) (e ω) (e X) := by
  refine ⟨?_, fun h => ⟨ez, e, chk, h⟩⟩
  rintro ⟨_, i, ci, ub⟩
  have eq : i = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf base a
    exact qval_unique_l (ci a s cs) (chk a s cs)
  subst i
  exact ub

/-- Once a bound appears it remains a bound in all later rows. -/
theorem unbounded_prefix (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal β)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (ha : M.mem α β) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (final : UnboundedAt Z ω X b D V U) : UnboundedAt Z ω X b B R cut := by
  obtain_dep ⟨ez, e, chk, ub⟩ := final
  have link := sys.links α β B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  obtain_dep ⟨j, h⟩ := prefix_model Z (sys.stages α B R hb hr).order
    (sys.stages β D V hd hv).order link gen
  obtain_dep ⟨i, ci, comm⟩ := prefix_checks Z h sys hb hr e chk
  rw [← comm ω, ← comm X] at ub
  have family f (hf : f ∈ i X) :=
    reflect_graph h.zfc ez j h.injective h.full
      (ub.1 _ ((image_member_l j h.injective h.full).mpr hf))
  refine ⟨h.zfc, i, ci, family, fun g hg => ?_⟩
  obtain_dep ⟨x, hx, no⟩ := ub.2 (j g) (image_function_l j h.injective h.full hg)
  obtain ⟨f, hf, rfl⟩ := (h.full (i X) x).mp hx
  exact ⟨f, hf, fun le => no ((leStar_iff h.zfc ez j h.injective h.full (family f hf) hg).mpr le)⟩

/-- No first bound at an internally uncountable-cofinality limit.
Read a proposed bound as a subset of the checked cartesian square and
move its name to a good row above the reading stage. -/
theorem unbounded_limit_for (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs true ω F) (proper : Proper_d pairs ω D V D)
    (lim : BoundedLimit Z ω β)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ f, M.mem f X → M.IsSetFunctionFromTo pairs f ω ω) :
    UnboundedAt Z ω X b D V U ↔ ∀ α, M.mem α β →
      ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧ Entry_d M a B F ∧ Entry_d M a R K ∧
        UnboundedAt Z ω X b B R (fun p => M.mem p B ∧ U p) := by
  have ord := lim.1.1
  constructor
  · intro final α ha
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd ha
    exact ⟨α, B, R, ha, fun _ h => h, hb, hr, unbounded_prefix Z sys ord hd hv gen ha hb hr final⟩
  intro cofinal
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  have small : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain_dep ⟨ez, e, chk, full, inj, _, read⟩ := read_with_cover Z hw count sys support proper lim hd hv gen
  refine ⟨ez, e, chk, ?_, fun g hg => ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := (full X x).mp hx
    exact image_function_l e inj full (family f hf)
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  obtain_dep ⟨α, C, L, r, ha, hc, hl, _, nr, val⟩ := read g (graph_sub ez square hg)
  obtain_dep ⟨a, B, R, lt, le, hb, hr, good⟩ := cofinal α ha
  have name := row_name_l (sys.links α a C L B R hc hl hb hr le) nr
  have st := sys.stages a B R hb hr
  have link := sys.links a β B R D V hb hr hd hv (ord.transitive.memberSubset lt)
  obtain_dep ⟨j, h⟩ := prefix_model Z st.order (sys.stages β D V hd hv).order link gen
  obtain_dep ⟨i, ci, comm⟩ := prefix_checks Z h sys hb hr e chk
  obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) name
  have same := qval_unique_l (h.names y r vy) val
  rw [← same, ← comm ω] at hg
  have fn := reflect_graph h.zfc ez j h.injective h.full hg
  have ub := (unbounded_at_iff Z st.base h.zfc i ci).mp good
  obtain_dep ⟨f, hf, no⟩ := ub.2 y fn
  rw [← same, ← comm ω, ← comm X]
  exact ⟨j f, (image_member_l j h.injective h.full).mpr hf,
    fun le => no ((leStar_iff h.zfc ez j h.injective h.full (ub.1 f hf) fn).mp le)⟩

theorem unbounded_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf β) (large : M.mem ω cf)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ f, M.mem f X → M.IsSetFunctionFromTo pairs f ω ω) :
    UnboundedAt Z ω X b D V U ↔ ∀ α, M.mem α β →
      ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧ Entry_d M a B F ∧ Entry_d M a R K ∧
        UnboundedAt Z ω X b B R (fun p => M.mem p B ∧ U p) :=
  unbounded_limit_for Z hw it.1 it.2.1 (row_iteration_proper_l Z hw rule pr it β D V hd hv)
    (bounded_limit_of_large Z hc large) hd hv gen family

end InfinitaryCombinatorics.CountableSupport
