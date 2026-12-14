import MathiasReal

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mathias

variable (M : Structure.{u}) in
set_predicate Gap_d / gap_m (f x y) in M :=
  ⟪x ∈ y ∧ (∀ i ∈ x, ∀ v, entry_sat_l(i, v, f) → v ∈ y)⟫

variable (M : Structure.{u}) in
set_predicate Jump_d / jump_m (f i x y) in M :=
  ⟪i ∈ y ∧ gap_sat_l(f, x, y)⟫

variable (M : Structure.{u}) in
set_predicate Rapid_d / rapid_m (f p) in M :=
  ⟪∃ s a, kpair_sat_l(p, s, a) ∧ (∀ x ∈ a, ∀ y ∈ a, x ∈ y → gap_sat_l(f, x, y))⟫

variable {ω A T top f : M.Domain}

variable (M : Structure.{u}) in
set_predicate InclusiveGap_d / inclusiveGap_m (f x y) in M :=
  ⟪x ∈ y ∧ (∀ i ∈ x, ∀ v, entry_sat_l(i, v, f) → v ∈ y) ∧
    ∀ v, entry_sat_l(x, v, f) → v ∈ y⟫

variable (M : Structure.{u}) in
set_predicate InclusiveJump_d / inclusiveJump_m (f i x y) in M :=
  ⟪i ∈ y ∧ inclusiveGap_sat_l(f, x, y)⟫

/-- Include the current endpoint in the finite bound, so that a decision
at x can choose a new threshold strictly below every subsequent point. -/
theorem sparse_inclusive (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo pairs f ω ω)
    {s a} (pool : StemPool_d pairs ω s a) :
    ∃ b, StemPool_d pairs ω s b ∧ M.MemberSubset b a ∧
      ∀ x, M.mem x b → ∀ y, M.mem y b → M.mem x y → InclusiveGap_d M f x y := by
  let ρ := (Definable.nilEnv f).push f
  let φ : UnarySchema (1+2) := {
    code := closedₛ inclusiveJump_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i x y : φ.denote ((ρ.push i).push x) y ↔ InclusiveJump_d M f i x y :=
    readₛ inclusiveJump_sat_l M Z.1 (((ρ.push i).push x).push y) (.bound 3) (.bound 2) (.bound 1) .newest
  have ord := hw.isOrdinal kp
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨p, hp, _⟩ := pool.2.2.2.1 o ho
  obtain_dep ⟨g, seq, _, next⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw hp (by
    intro i x hi hx
    obtain_dep ⟨n, hn, bound⟩ := ZF.omega_prefix_bound_l zf hw fn (pool.2.1 x hx)
    have bigger (k l : M.Domain) (hk : M.mem k ω) (hl : M.mem l ω) :
        ∃ y, M.mem y a ∧ M.mem k y ∧ M.mem l y := by
      rcases ord.wellOrder.linear.compare k hk l hl with eq | kl | lk
      · obtain_dep ⟨y, hy, ly⟩ := pool.2.2.2.1 l hl
        exact ⟨y, hy, (Z.1.eq_of_same_members k l eq).symm ▸ ly, ly⟩
      · obtain_dep ⟨y, hy, ly⟩ := pool.2.2.2.1 l hl
        exact ⟨y, hy, (ord.mem (pool.2.1 y hy)).transitive l ly k kl, ly⟩
      · obtain_dep ⟨y, hy, ky⟩ := pool.2.2.2.1 k hk
        exact ⟨y, hy, ky, (ord.mem (pool.2.1 y hy)).transitive k ky l lk⟩
    obtain_dep ⟨m, hm, im, xm⟩ := bigger i x hi (pool.2.1 x hx)
    obtain_dep ⟨y, hy, my, ny⟩ := bigger m n (pool.2.1 m hm) hn
    have tr := (ord.mem (pool.2.1 y hy)).transitive
    exact ⟨y, hy, (read i x y).mpr ⟨tr m my i im, tr m my x xm,
      (fun j hj w jw => tr n ny w (bound j w (Or.inl hj) jw)),
      fun w xw => tr n ny w (bound x w (Or.inr rfl) xw)⟩⟩)
  let ψ : BinarySchema 1 := { code := closedₛ inclusiveGap_m (.bound 2) (.bound 1) .newest }
  have rel x y : ψ.denote ρ x y ↔ InclusiveGap_d M f x y :=
    readₛ inclusiveGap_sat_l M Z.1 ((ρ.push x).push y) (.bound 2) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ ρ hw seq (by
    intro x y z _ _ hz xy yz
    have tr := (ord.mem (pool.2.1 z hz)).transitive y ((rel y z).mp yz).1
    have h := (rel x y).mp xy
    exact (rel x z).mpr ⟨tr _ h.1, (fun i hi v iv => tr _ (h.2.1 i hi v iv)),
      fun v xv => tr _ (h.2.2 v xv)⟩)
    (fun i j x y ij ix jy => (rel x y).mpr ((read i x y).mp (next i j x y ij ix jy)).2)
  obtain_dep ⟨b, range⟩ := ZF.exists_range_of_setFunction zf pairs seq.1 seq.2.1
  have sub : M.MemberSubset b a := fun m hm =>
    ((range m).mp hm).elim fun _ h => seq.output_mem_of_pairMember h
  refine ⟨b, ⟨pool.1, fun m hm => pool.2.1 m (sub m hm), pool.2.2.1, ?_,
    fun i hi j hj => pool.2.2.2.2 i hi j (sub j hj)⟩, sub, ?_⟩
  · intro i hi
    obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨x, _, ix⟩ := seq.2.2 i hi
    obtain_dep ⟨y, _, jy⟩ := seq.2.2 j hj
    exact ⟨y, (range y).mpr ⟨j, jy⟩, ((read i x y).mp (next i j x y ij ix jy)).1⟩
  · intro x hx y hy xy
    obtain_dep ⟨i, ix⟩ := (range x).mp hx
    obtain_dep ⟨j, jy⟩ := (range y).mp hy
    rcases ord.wellOrder.linear.compare i (seq.input_mem_of_pairMember ix)
        j (seq.input_mem_of_pairMember jy) with eq | ij | ji
    · have e := Z.1.eq_of_same_members i j eq
      subst j
      exact (KP.mem_irrefl_d kp y ((seq.1.2 i x y ix jy) ▸ xy)).elim
    · exact (rel x y).mp (chain i j x y ij ix jy)
    · have yx := ((rel y x).mp (chain j i y x ji jy ix)).1
      exact (KP.mem_irrefl_d kp x ((ord.mem (pool.2.1 x (sub x hx))).transitive y yx x xy)).elim

/-- Thin an arbitrary unbounded reservoir so each new point bounds f
on the initial segment below every earlier point. -/
theorem sparse (hw : M.IsOmega ω) (fn : M.IsSetFunctionFromTo pairs f ω ω)
    {s a} (pool : StemPool_d pairs ω s a) :
    ∃ b, StemPool_d pairs ω s b ∧ M.MemberSubset b a ∧
      ∀ x, M.mem x b → ∀ y, M.mem y b → M.mem x y → Gap_d M f x y := by
  obtain_dep ⟨b, hb, sub, gaps⟩ := sparse_inclusive Z hw fn pool
  refine ⟨b, hb, sub, fun x hx y hy xy => ?_⟩
  have gap := gaps x hx y hy xy
  exact ⟨gap.1, gap.2.1⟩

theorem rapid {G : M.Domain → Prop} (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (gen : Generic_d M A T A G) (fn : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ p, G p ∧ Rapid_d M f p := by
  let ρ := (Definable.nilEnv f).push f
  let φ : UnarySchema 1 := { code := closedₛ rapid_m (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Rapid_d M f q :=
    readₛ rapid_sat_l M Z.1 (ρ.push q) (.bound 1) .newest
  suffices ∃ q, G q ∧ φ.denote ρ q by
    obtain_dep ⟨q, hq, h⟩ := this
    exact ⟨q, hq, (read q).mp h⟩
  apply meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨b, hb, ba, gap⟩ := sparse Z hw fn pool
  obtain_dep ⟨q, qs⟩ := (pairs).total s b
  have hq := (pos.1 q).mpr ⟨s, b, qs, hb⟩
  exact ⟨q, hq, (pos.2.2.1 q p).mpr ⟨hq, hp, s, b, s, a, qs, ps, fun _ h => h, ba,
    fun _ h => Or.inl h⟩, (read q).mpr ⟨s, b, qs, gap⟩⟩

end Mathias

variable (M : Structure.{u}) in
set_predicate Strict_d / strict_m (ω f g) in M :=
  ⟪∃ n ∈ ω, ∀ i ∈ ω, n ∈ i → ∀ x y, entry_sat_l(i, x, f) → entry_sat_l(i, y, g) → x ∈ y⟫

namespace Mathias

variable (M : Structure.{u}) in
set_predicate TwoPoints_d / twoPoints_m (Y i y) in M :=
  ⟪y ∈ Y ∧ ∃ x ∈ Y, i ∈ x ∧ x ∈ y⟫

/-- Choose two points above i. The second one eventually strictly
dominates each old function, since a tail lies in a sparse reservoir. -/
theorem dominates {N : Structure.{u}} (Z' : N.Models ZFC) {ω A T top}
    (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    (nat : N.IsOmega (j ω)) {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun q => N.mem (j q) H)) :
    let I := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → Strict_d N (j ω) (j f) g := by
  intro I
  obtain_dep ⟨Y, yw, big, tail⟩ := real Z Z' hw pos j inj full sub gen
  let ρ := (Definable.nilEnv Y).push Y
  let φ : BinarySchema 1 := { code := closedₛ twoPoints_m (.bound 2) (.bound 1) .newest }
  have read i y : φ.denote ρ i y ↔ TwoPoints_d N Y i y :=
    readₛ twoPoints_sat_l N ((ρ.push i).push y) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g, fn, choose⟩ := ZFC.uniformize_formula_l I Z' φ ρ (X := j ω) (Y := j ω) (by
    intro i hi
    obtain_dep ⟨x, hx, ix⟩ := big i hi
    obtain_dep ⟨y, hy, xy⟩ := big x (yw x hx)
    exact ⟨y, yw y hy, (read i y).mpr ⟨hy, x, hx, ix, xy⟩⟩)
  refine ⟨g, fn, ?_⟩
  intro f hf
  obtain_dep ⟨p, hp, s, a, ps, gap⟩ := rapid Z hw pos gen hf
  obtain_dep ⟨n, hn, bound⟩ := tail p s a hp ps
  have ord := nat.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z'))
  refine ⟨n, hn, ?_⟩
  intro i hi ni v y iv iy
  obtain_dep ⟨hy, x, hx, ix, xy⟩ := (read i y).mp (choose i y iy)
  have nx := (ord.mem (yw x hx)).transitive i ix n ni
  have ny := (ord.mem (yw y hy)).transitive x xy n nx
  obtain ⟨r, hr, rfl⟩ := (full a x).mp (bound x hx nx)
  obtain ⟨t, ht, rfl⟩ := (full a y).mp (bound y hy ny)
  obtain ⟨k, hk, rfl⟩ := (full ω i).mp hi
  obtain_dep ⟨w, _, kw⟩ := hf.2.2 k hk
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have eq : v = j w := by
    obtain_dep ⟨q, qv, qf⟩ := iv
    obtain ⟨c, hc, rfl⟩ := (full f q).mp qf
    obtain_dep ⟨l, d, cl⟩ := hf.1.1 c hc
    obtain ⟨same, e⟩ := kpair_injective_l N qv (image_kpair_l j full cl)
    have el := inj same
    subst l
    exact e.trans (congrArg j (hf.1.2 k d w ⟨c, cl, hc⟩ kw))
  rw [eq]
  exact mem.mpr ((gap r hr t ht (mem.mp xy)).2 k (mem.mp ix) w kw)

end Mathias

end InfinitaryCombinatorics.CountableSupport
