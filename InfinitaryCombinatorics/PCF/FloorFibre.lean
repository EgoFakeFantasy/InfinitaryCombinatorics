import InfinitaryCombinatorics.PCF.FloorGraphLaw

/-!
# A positive domain with a first divergent hit of the minimum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- The domain consists of all stations admitting a hit after the
fixed cutoff. No arbitrary thinning or choice of a sparse subladder. -/
def floorSites (Z : Set (Point δ × ℕ)) (b : ℕ) : Set (Point δ) :=
  {j | ∃ n ≥ b, (j,n+1) ∈ Z}

theorem RectangleFloor.domain (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (b : ℕ) :
    (K.localize (floorSites (G ρ) b)).IsProper := by
  obtain ⟨W,hw,he,ht⟩ := q.minimum.1
  have hh : W.Eventually (G ρ) := (hw.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular h.aleph) (rowArray_progressive h.aleph h.size)
      (h.system.generates _) hw ht)
  rw [Ideal.localize_isProper_iff]
  intro hs
  exact (hw.pushforward Prod.fst).not_small_and_compl_small (floorSites (G ρ) b)
    ⟨rowRectangle.fst_le he _ hs,rowRectangle.project_hit he hh b⟩

theorem first_floor_hit {Z : Set (Point δ × ℕ)} {b : ℕ}
    (hh : J.Eventually (floorSites Z b)) (hc : ∀ m ≥ b, J.Eventually fun j => (j,m+1) ∉ Z) :
    ∃ f : Point δ → ℕ, HeightDiverges J f ∧ J.Eventually fun j =>
      (j,f j+1) ∈ Z ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ Z := by
  classical
  have hs (j) : ∃ n : ℕ, j ∈ floorSites Z b →
      b ≤ n ∧ (j,n+1) ∈ Z ∧ ∀ m ≥ b, m < n → (j,m+1) ∉ Z := by
    by_cases he : ∃ n ≥ b, (j,n+1) ∈ Z
    · exact ⟨Nat.find he,fun _ => ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,
        fun m hm hl hv => (Nat.find_min he hl) ⟨hm,hv⟩⟩⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose f hf using hs
  have hgood := J.eventually_mono hh hf
  have hne (m : ℕ) : J.Eventually fun j => f j ≠ m := by
    by_cases hm : b ≤ m
    · refine J.eventually_mono (J.eventually_and hgood (hc m hm)) ?_
      exact fun j hj he => hj.2 (he ▸ hj.1.2.1)
    exact J.eventually_mono hgood fun _ hj he => hm (he ▸ hj.1)
  refine ⟨f,?_,J.eventually_mono hgood fun _ hj => hj.2⟩
  intro n
  induction n with
  | zero => exact J.eventually_mono (hne 0) fun _ hj => Nat.pos_of_ne_zero hj
  | succ n ih =>
    exact J.eventually_mono (J.eventually_and ih (hne (n+1)))
      fun _ hj => lt_of_le_of_ne hj.1 hj.2.symm

theorem FirstGapLadder.floor_misses (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hρ : ρ < horizontalRow k 0 t) :
    ∃ b, ∀ m ≥ b, K.Eventually fun j => (j,m+1) ∉ G ρ := by
  have hlt : ρ ≤ omegaStep (k t) := Order.lt_succ_iff.mp hρ
  rcases hlt.lt_or_eq with hl|hl
  · obtain ⟨b,hb⟩ := p.height_first h hl
    refine ⟨a+b,fun m hm => he _ ?_⟩
    obtain ⟨u,hu⟩ := hb (m-a) (by omega)
    apply slope_tail
    refine ⟨u,fun x hx => ?_⟩
    simpa only [Nat.add_sub_of_le (show a ≤ m by omega)] using hu x hx
  have hnone : ¬ Possible (rowArray k) ρ :=
    fun hh => (omegaStep_singular (h.aleph t)).not_isRegular (hl ▸ hh.1)
  rw [h.system.empty _ hnone]
  exact ⟨0,fun _ _ => K.eventually_of_forall fun _ hh => hh⟩

end InfinitaryCombinatorics.PCF
