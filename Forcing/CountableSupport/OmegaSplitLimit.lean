import MillerOmegaSplit
import UnboundedLimit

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

/-- Read a whole sequence at once. Arbitrary coding outside the
cartesian square is immaterial to the rows. -/
theorem omega_split_limit_bounded {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (lim : BoundedLimit Z ω β)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ x, M.mem x X → M.MemberSubset x ω)
    (cofinal : ∀ α, M.mem α β → ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧
      Entry_d M a B F ∧ Entry_d M a R K ∧
      Miller.CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b B R (fun p => M.mem p B ∧ U p)) :
    Miller.CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U := by
  have ord := lim.1.1
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  have small : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain_dep ⟨ez, e, chk, full, inj, _, read⟩ := read_subsets_bounded Z hw count rule pr it lim hd hv gen
  refine ⟨ez, e, chk, ?_, fun Y big => ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := (full X x).mp hx
    exact (subset_iff e inj full).mpr (family f hf)
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  obtain_dep ⟨Y₀, cutY⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e W)
  have sub : (later).MemberSubset Y₀ (e W) := fun x hx => ((cutY x).mp hx).2
  have rows : ManyRows_d (later) (e ω) Y₀ := by
    intro l hl n hn
    obtain_dep ⟨m, hm, nm, a, lm, ay⟩ := big l hl n hn
    exact ⟨m, hm, nm, a, lm, (cutY a).mpr ⟨ay, (square a).mpr ⟨l, hl, m, hm, lm⟩⟩⟩
  obtain_dep ⟨α, C, L, r, ha, hc, hl, _, nr, val⟩ := read Y₀ sub
  obtain_dep ⟨a, B, R, lt, le, hb, hr, good⟩ := cofinal α ha
  have name := row_name_l (it.1.links α a C L B R hc hl hb hr le) nr
  have st := it.1.stages a B R hb hr
  have link := it.1.links a β B R D V hb hr hd hv (ord.transitive.memberSubset lt)
  obtain_dep ⟨j, h⟩ := prefix_model Z st.order (it.1.stages β D V hd hv).order link gen
  obtain_dep ⟨i, ci, comm⟩ := prefix_checks Z h it.1 hb hr e chk
  obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) name
  have same := qval_unique_l (h.names y r vy) val
  obtain_dep ⟨_, i₀, ci₀, split⟩ := good
  have eq : i₀ = i := by
    funext x
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base x
    exact qval_unique_l (ci₀ x s cs) (ci x s cs)
  subst i₀
  rw [← same, ← comm ω] at rows
  have mem {a b} : j a ∈ j b ↔ a ∈ b := image_member_l j h.injective h.full
  have edge := image_entry_iff_l j h.injective h.full
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l h.zfc))) ez.1
  obtain_dep ⟨x, hx, both⟩ := split.2 y (by
    intro l hl n hn
    obtain_dep ⟨m, hm, nm, lm⟩ := rows _ (mem.mpr hl) _ (mem.mpr hn)
    obtain ⟨v, hv, rfl⟩ := (h.full (i ω) m).mp hm
    exact ⟨v, hv, mem.mp nm, (edge l v y).mpr lm⟩)
  rw [← comm X, ← comm ω]
  refine ⟨j x, mem.mpr hx, fun l hl n hn => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (h.full (i ω) l).mp hl
  obtain ⟨t, ht, rfl⟩ := (h.full (i ω) n).mp hn
  have liftRow m (km : Entry_d (extension_l M zf B R B (fun p => M.mem p B ∧ U p)) k m y) : Entry_d (later) (j k) (j m) Y := by
    have ky := (edge k m y).mp km
    rw [same] at ky
    obtain_dep ⟨p, pair, py⟩ := ky
    exact ⟨p, pair, ((cutY p).mp py).1⟩
  obtain_dep ⟨⟨m, hm, tm, mx, km⟩, v, hv, tv, vx, kv⟩ := both k hk t ht
  exact ⟨⟨j m, mem.mpr hm, mem.mpr tm, mem.mpr mx, liftRow m km⟩,
    j v, mem.mpr hv, mem.mpr tv, fun h => vx (mem.mp h), liftRow v kv⟩

theorem omega_split_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf β) (large : M.mem ω cf)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ x, M.mem x X → M.MemberSubset x ω)
    (cofinal : ∀ α, M.mem α β → ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧
      Entry_d M a B F ∧ Entry_d M a R K ∧
      Miller.CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b B R (fun p => M.mem p B ∧ U p)) :
    Miller.CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U :=
  omega_split_limit_bounded Z hw rule pr it (bounded_limit_of_large Z hc large) hd hv gen family cofinal

end InfinitaryCombinatorics.CountableSupport
