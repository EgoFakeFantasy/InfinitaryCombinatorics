import MillerBase

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω D b A T S : M.Domain} {G : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A G

theorem mono_image {N : Structure.{u}} (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {X Y} (mono : MonoSet_d M Y X) : MonoSet_d N (e Y) (e X) := by
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  rcases mono with yes | no
  · exact Or.inl ((subset_iff e inj full).mpr yes)
  refine Or.inr (fun z hz => ?_)
  obtain ⟨i, hi, rfl⟩ := (full X z).mp hz
  exact fun h => no i hi (mem.mp h)

/-- Properness covers new countable collections of base members by
old ones. Only the ultrafilter decision clause needs a separate proof. -/
theorem pbase_of_decisions (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    (O : Cond_order_d M A T A) (pr : Proper_d pairs ω A T A)
    (gen : Generic_d M A T A G) (gb : G b) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M b a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (decide : ∀ Y, (later).MemberSubset Y (e ω) →
      ∃ X, X ∈ e D ∧ MonoSet_d (later) Y X) : PBase_d (pairing ez) (e ω) (e D) := by
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  refine ⟨?_, decide, ?_, ?_⟩
  · intro x hx
    obtain ⟨X, xd, rfl⟩ := (full D x).mp hx
    exact (infinite_iff e inj full).mpr (base.1 X xd)
  · intro x hx y hy n hn
    obtain ⟨X, xd, rfl⟩ := (full D x).mp hx
    obtain ⟨Y, yd, rfl⟩ := (full D y).mp hy
    obtain ⟨k, hk, rfl⟩ := (full ω n).mp hn
    obtain_dep ⟨V, vd, vx, vy, tail⟩ := base.2.2.1 X xd Y yd k hk
    refine ⟨e V, mem.mpr vd, (subset_iff e inj full).mpr vx, (subset_iff e inj full).mpr vy,
      fun z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (full V z).mp hz
    exact mem.mpr (tail i hi)
  intro L sub small
  obtain_dep ⟨R, rd, count, cover⟩ := proper_set_cover_l O Z gen hw pr gb e checks sub small
  obtain_dep ⟨B, bd, bound⟩ := base.2.2.2 R rd count
  refine ⟨e B, mem.mpr bd, fun y hy => ?_⟩
  obtain ⟨Y, yr, rfl⟩ := (full R y).mp (cover y hy)
  obtain_dep ⟨n, hn, tail⟩ := bound Y yr
  refine ⟨e n, mem.mpr hn, fun z hz nz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (full B z).mp hz
  exact mem.mpr (tail i hi (mem.mp nz))

namespace Miller

/-- The original base still generates a P-point. No CH hypothesis. -/
theorem preserve_pbase (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (base : PBase_d pairs ω D) : PBase_d (pairing ez) (e ω) (e D) := by
  obtain ⟨pre, top⟩ := order_top Z hw pos
  have O : Cond_order_d M A T A := ⟨pre.1, pre.2, fun p _ pa =>
    (KP.mem_irrefl_d kp A ((pos.2.2.2 p A).mp pa).2.1).elim⟩
  obtain_dep ⟨p, gp⟩ := gen.inhabited
  have gt := gen.upward p S gp top.1 (top.2 p (gen.proper p gp).1)
  apply pbase_of_decisions Z hw base O (proper Z hw pos) gen gt ez e checks full inj
  intro Y _
  obtain_dep ⟨X, xd, mono⟩ := old_homogeneous_in Z (PBase_d.reservoir Z hw base) hw pos gen e checks Y
  refine ⟨e X, (image_member_l e inj full).mpr xd, ?_⟩
  rcases mono with yes | no
  · refine Or.inl (fun z hz => ?_)
    obtain ⟨i, hi, rfl⟩ := (full X z).mp hz
    exact yes i hi
  refine Or.inr (fun z hz => ?_)
  obtain ⟨i, hi, rfl⟩ := (full X z).mp hz
  exact no i hi

variable {α β B R δ F K : M.Domain}

theorem pbase_successor {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (ha : Entry_d M β A F) (ht : Entry_d M β T K) (gen : Generic_d M A T A G)
    (before : CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b B R (fun p => M.mem p B ∧ G p)) :
    CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b A T G := by
  exact checked_successor Z (fun _ C => PBase_d (pairing C))
    (pBase_m (.bound 1) .newest)
    (fun _ C η => pBase_sat_l (pairing C) C.1 η (.bound 1) .newest)
    (fun _ C _ _ _ _ X _ wn pos gen => preserve_pbase C wn pos gen (D := X))
    hw it succ hb hr ha ht gen before

end Miller

/-- At uncountable cofinality the decision for each new real is
obtained in an earlier quotient. The pseudointersections come
directly from proper covering at the terminal row. -/
theorem pbase_limit_bounded {β F K δ} {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (lim : BoundedLimit Z ω β)
    (ha : Entry_d M β A F) (ht : Entry_d M β T K) (gen : Generic_d M A T A G)
    (base : PBase_d pairs ω D)
    (cofinal : ∀ α, M.mem α β → ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧
      Entry_d M a B F ∧ Entry_d M a R K ∧
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b B R (fun p => M.mem p B ∧ G p)) :
    Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b A T G := by
  have ord := lim.1.1
  have st := it.1.stages β A T ha ht
  have proper := row_iteration_proper_l Z hw rule pr it β A T ha ht
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  have count : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨ez, e, chk, full, inj, _, read⟩ := read_subsets_bounded Z hw count rule pr it lim ha ht gen
  refine ⟨ez, e, chk, pbase_of_decisions Z hw base st.order proper gen gb ez e chk full inj ?_⟩
  intro Y sub
  obtain_dep ⟨α, C, L, r, hα, hC, hL, _, nr, val⟩ := read Y sub
  obtain_dep ⟨a, B, R, lt, le, hb, hr, _, i, ci, good⟩ := cofinal α hα
  have name := row_name_l (it.1.links α a C L B R hC hL hb hr le) nr
  have row := it.1.stages a B R hb hr
  have link := it.1.links a β B R A T hb hr ha ht (ord.transitive.memberSubset lt)
  obtain_dep ⟨j, h⟩ := prefix_model Z row.order st.order link gen
  have comm x : j (i x) = e x := by
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf row.base x
    exact qval_unique_l (h.names _ _ (ci x s cs)) (chk x s cs)
  obtain_dep ⟨y, vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ G p) name
  have same := qval_unique_l (h.names y r vy) val
  rw [← same, ← comm ω] at sub
  obtain_dep ⟨X, xd, mono⟩ := good.2.1 y ((subset_iff j h.injective h.full).mp sub)
  rw [← same, ← comm D]
  exact ⟨j X, (image_member_l j h.injective h.full).mpr xd, mono_image j h.injective h.full mono⟩

theorem pbase_limit {β F K δ} {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {cf}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (hc : M.IsCofinality pairs cf β) (large : M.mem ω cf)
    (ha : Entry_d M β A F) (ht : Entry_d M β T K) (gen : Generic_d M A T A G)
    (base : PBase_d pairs ω D)
    (cofinal : ∀ α, M.mem α β → ∃ a B R, M.mem a β ∧ M.MemberSubset α a ∧
      Entry_d M a B F ∧ Entry_d M a R K ∧
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b B R (fun p => M.mem p B ∧ G p)) :
    Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b A T G :=
  pbase_limit_bounded Z hw rule pr it (bounded_limit_of_large Z hc large) ha ht gen base cofinal

end InfinitaryCombinatorics.CountableSupport
