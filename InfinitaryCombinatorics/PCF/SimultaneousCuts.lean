import InfinitaryCombinatorics.PCF.GeneratorBands
import InfinitaryCombinatorics.PCF.PcfCutClub

/-!
# Aligning all finite successor generators at a cut

The simultaneous club argument for Sh:805, Theorem 2.8. Each
global band reflects a local label, and each local row falls under
one of the generators up to its own height. Distinct bands force
the only possible matching of this finite triangular table.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ δ : Cardinal.{u}} {n : ℕ}
  {k : Point δ → Cardinal.{u}} {B : I → Set I}
  {g : Fin n → I} {r : Fin n → Point δ → I}

/-- Intersect finitely many clubs without having to choose a
distinguished index. -/
theorem finite_club_all (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {P : Fin n → Point δ → Prop}
    (h : ∀ j, ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, P j i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ j, P j i := by
  have ho : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := ho.trans_ne hu.ne'
  choose C hc he using h
  have hlt : Cardinal.lift.{u} #(Fin n) < Cardinal.lift.{0} (Order.cof (Point δ)) := by
    rw [lift_mk_fin,ho]
    exact natCast_lt_aleph0.trans ((Cardinal.lift_aleph0.{0,u}).symm.trans_lt
      (Cardinal.lift_lt.mpr hu))
  exact ⟨_,IsClub.iInter hcf hlt hc,fun i hi j => he j i (mem_iInter.mp hi j)⟩

/-- At a club of cuts, every cofinal family accumulates from below.
The coordinates may be arbitrarily ordered and may repeat. -/
theorem continuous_club_hits (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hb : ∀ i, k i < μ)
    (ht : ∀ ξ < μ, ∃ i, ξ < k i) {S : Set I}
    (hs : ∀ ξ < μ, ∃ z ∈ S, ξ < a z ∧ a z < μ) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C,
      ∀ ξ < k i, ∃ z ∈ S, ξ < a z ∧ a z < k i := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  choose z hz hl using fun i => hs _ (hb i)
  choose f hf using fun i => ht _ (hl i).2
  have hD := diagonalClubHypothesis_of_small_initial_segments hcf
    (smallInitialSegments_ord_toType_of_isRegular hd) (fun i => Ici (f i)) (fun _ => PcfProject.isClub_Ici _)
  have hL := strictLimitPoints_isClub hcf (show IsCofinal (univ : Set (Point δ)) from
    fun i => ⟨i,trivial,le_rfl⟩)
  refine ⟨_,hD.inter hcf hL,fun i hi ξ hξ => ?_⟩
  obtain ⟨j,hj,h⟩ := hc i (isSuccLimit_of_mem_strictLimitPoints_univ hi.2) _ hξ
  exact ⟨_,hz j,h.trans (hl j).1,(hf j).trans_le (hg.monotone (hi.1 j hj))⟩

theorem SuccessorProbes.high_rows (p : SuccessorProbes a μ k g r)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (h : SmoothOn a a B) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ j, ∃ l ≤ j, r j i ∈ B (g l) := by
  apply finite_club_all hd hu
  intro j
  let W : Set I := {z | ∃ l ≤ j, z ∈ B (g l)}
  have hp (i) := p.size.trans_lt (p.large i)
  refine finStep_club_cover (n := j.val+1) (W := W) hd hu hl hm hb hc p.reg hp (r j)
    (fun i => p.large _) ?_ ?_ ?_ ?_
  · intro i
    rw [p.row]
    exact finStep_lt (max_lt hl (hb i)) hm _
  · intro ξ hξ
    obtain ⟨i,hi⟩ := ht ξ hξ
    apply (pointNS_normal hd hu).2 {z | ¬ ξ < a (r j z)}
    refine ⟨_,PcfProject.isClub_Ici i,fun z hz hn => hn ?_⟩
    rw [p.row]
    exact (hi.trans_le ((hg.monotone hz).trans (le_max_right _ _))).trans (lt_finStep_succ _ _)
  · obtain ⟨i,hi⟩ := ht δ hl
    apply (pointNS_normal hd hu).2 {z | ¬ a (r j z) ≤ finStep (k z) (j.val + 1)}
    refine ⟨_,PcfProject.isClub_Ici i,fun z hz hn => hn ?_⟩
    rw [p.row,max_eq_right (hi.trans_le (hg.monotone hz)).le]
  intro l
  let m : Fin n := ⟨l.val,by omega⟩
  exact ⟨_,p.top m ▸ h.generates (g m),
    fun _ hz => ⟨m,Nat.le_of_lt_succ l.isLt,hz⟩⟩

/-- The only upper-triangular permutation of a finite chain is the
identity. No monotonicity of the map itself is assumed. -/
theorem fin_triangular_identity {f : Fin n → Fin n}
    (hf : Function.Injective f) (h : ∀ i, i ≤ f i) (j : Fin n) : f j = j := by
  refine wellFounded_lt.induction (C := fun i => f i = i) j ?_
  intro i ih
  obtain ⟨l,hl⟩ := Finite.surjective_of_injective hf i
  have hle : l ≤ i := (h l).trans_eq hl
  exact congrArg f (show i = l by
    rcases hle.eq_or_lt with he | ht
    · exact he.symm
    · exact hl.symm.trans (ih l ht)) |>.trans hl

/-- At every suitable limit cut, a cofinal band must contain at
least one local label. The finite triangular constraint then
determines *all* of these labels together. -/
theorem SuccessorProbes.band_alignment (p : SuccessorProbes a μ k g r)
    (h : SmoothOn a a B) (hcl : ∀ z, pcfClosure a (B z) = B z)
    {i : Point δ} (hi : δ < k i) (hm : (k i).IsSingular)
    (hpp : pseudopower (k i) ≤ finStep (k i) n)
    (hcover : ∀ j, ∃ l ≤ j, r j i ∈ B (g l))
    (hband : ∀ j, ∀ ξ < k i, ∃ z ∈ generatorBand B g j, ξ < a z ∧ a z < k i) :
    ∀ j, r j i ∈ generatorBand B g j := by
  have hp (z) := p.size.trans_lt (p.large z)
  have hex (j : Fin n) : ∃ l, r l i ∈ generatorBand B g j := by
    obtain ⟨τ,hτ,hp',hs⟩ := cofinal_support_pp hm p.reg (hband j)
    obtain ⟨l,he⟩ := mem_finStep_interval (Order.succ_le_iff.mp hτ) (hp'.trans hpp)
    have eq : a (r l i) = τ := by rw [p.row,max_eq_right hi.le,he]
    refine ⟨l,?_⟩
    rw [← generatorBand_closed p.reg hp h hcl g j]
    change OnSupport a _ (a _)
    exact eq.symm ▸ hs
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j l he
    exact generatorBand_unique (hf j) (show r (f j) i ∈ generatorBand B g l by rw [he]; exact hf l)
  have hge (j) : j ≤ f j := by
    obtain ⟨l,hl,hm⟩ := hcover (f j)
    exact le_of_not_gt fun hh => (hf j).2 l (hl.trans_lt hh) hm
  intro j
  simpa only [fin_triangular_identity hinj hge j] using hf j

/-- A single club of cuts is sufficient, simultaneously for all
successor levels in the tower. -/
theorem SuccessorProbes.aligned_club (p : SuccessorProbes a μ k g r)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (hpp : ∀ i, δ < k i → (k i).IsSingular → pseudopower (k i) ≤ finStep (k i) n)
    (h : SmoothOn a a B) (hcl : ∀ z, pcfClosure a (B z) = B z) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, δ < k i ∧ (k i).IsSingular ∧
      ∀ j, r j i ∈ generatorBand B g j := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨i₀,hi₀⟩ := ht _ hl
  have hL := strictLimitPoints_isClub hcf (show IsCofinal (univ : Set (Point δ)) from
    fun i => ⟨i,trivial,le_rfl⟩)
  have hp (z) := p.size.trans_lt (p.large z)
  have hs : StrictMono (a ∘ g) := by
    intro i j hij
    dsimp only [Function.comp_apply]
    rw [p.top,p.top]
    exact finStep_strictMono _ (Nat.succ_lt_succ hij)
  have hhit (j : Fin n) : ∀ ξ < μ, ∃ z ∈ generatorBand B g j, ξ < a z ∧ a z < μ := by
    intro ξ hξ
    obtain ⟨z,hz,he⟩ := (p.probe j ξ hξ).meets_band p.reg hp h hs
    exact ⟨z,he,hz⟩
  obtain ⟨C,hC,hrow⟩ := p.high_rows hd hu hl hm hg hc hb ht h
  obtain ⟨D,hD,hband⟩ := finite_club_all hd hu
    (fun j => continuous_club_hits hd hu hg hc hb ht (hhit j))
  refine ⟨_,((hC.inter hcf hD).inter hcf hL).inter hcf (PcfProject.isClub_Ici i₀),fun i hi => ?_⟩
  have hh := hi₀.trans_le (hg.monotone hi.2)
  have hs' := hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ hi.1.2) hu hh
  exact ⟨hh,hs',p.band_alignment h hcl hh hs' (hpp i hh hs') (hrow i hi.1.1.1) (hband i hi.1.1.2)⟩

end InfinitaryCombinatorics.PCF
