import InfinitaryCombinatorics.PCF.Sh805.SlopeTransfer

/-!
# The least reading of the rectangle over any prescribed station ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

def rectangleValues (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ)) : Set Cardinal.{u} :=
  {ξ | ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧ (rowRectangle K).Le W ∧
    HasTrueCofinality (frame (rowArray k) W) (length ξ)}

structure RectangleFloor (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (ρ τ : Cardinal.{u}) : Prop where
  proper : K.IsProper
  minimum : IsLeast (rectangleValues k K) ρ
  upper : ∀ ξ ∈ rectangleValues k K, ξ ≤ τ

theorem rowRectangle.extends_ladder (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (a : ℕ) :
    (gapRectangle e a univ univ).Le (rowRectangle K) := by
  rintro T ⟨b,hb⟩
  refine ⟨a+b,he _ (slope_tail ⟨b,fun x hx m hm => ?_⟩)⟩
  have ht := hb x (mem_univ _) hx (m-(a+1)) (mem_univ _) (by omega)
  rwa [show a+(m-(a+1))+1 = m by omega] at ht

theorem FirstGapLadder.rectangle_floor (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ ρ, k i < ρ ∧ RectangleFloor k K ρ (c 0) := by
  obtain ⟨V,hv,hv'⟩ := exists_ultrafilterDual_ideal_extending _ (rowRectangle.proper hk)
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hv
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min (rectangleValues k K) ⟨ξ,V,hv,hv',ht⟩
  have hg := rowRectangle.extends_ladder he a
  refine ⟨η,?_,hk,⟨hη,fun x hx => le_of_not_gt (hmin x hx)⟩,?_⟩
  · obtain ⟨W,hw,hl,ht'⟩ := hη
    exact p.escaping h hw (Ideal.le_trans hg hl) ht'
  rintro ζ ⟨W,hw,hl,hζ⟩
  exact h.system.tcf_le_of_mem hw hζ (hl _ (hg _ (p.upper_screen h hs univ univ)))

theorem RectangleFloor.full (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (he : ρ = τ) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ) := by
  have hr := rowArray_regular h.aleph
  apply tcf_of_all_extensions hr (rowArray_progressive h.aleph h.size)
    (rowRectangle.proper q.proper)
  intro W hw hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed hr hw
  have hx : ξ ∈ rectangleValues k K := ⟨W,hw,hl,ht⟩
  exact le_antisymm (q.upper _ hx) (he ▸ q.minimum.2 hx) ▸ ht

end InfinitaryCombinatorics.PCF

/-!
# The bottom generator is an exact test on every escaping graph
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem rowRectangle.graph_le (he : K.Le U) (hd : HeightDiverges U g) :
    (rowRectangle K).Le (U.pushforward fun j => (j,g j+1)) := by
  rintro T ⟨b,hb⟩
  apply U.subset_small (U.eventually_and
    (he _ hb : U.Eventually fun j => ∀ m > b, ¬ T (j,m)) (hd b))
  exact fun j hj hn => hn.1 _ (Nat.lt_succ_of_lt hn.2) hj

theorem RectangleFloor.graph (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (he : K.Le U) (hd : HeightDiverges U g)
    (ht : HasTrueCofinality (frame (pairedRow k g) U) (length ν)) :
    ρ ≤ ν ∧ ν ≤ τ ∧ (ν = ρ ↔ U.Eventually fun j => (j,g j+1) ∈ G ρ) := by
  have hv : ν ∈ rectangleValues k K :=
    ⟨_,hu.pushforward _,rowRectangle.graph_le he hd,
      (raw_height_iff h.aleph h.size hu g ν).mpr ht⟩
  refine ⟨q.minimum.2 hv,q.upper _ hv,⟨?_,fun he' => ?_⟩⟩
  · rintro rfl
    exact pairedRow_generator h.aleph h.size h.system hu ht
  exact le_antisymm (pairedRow_le_of_generator h.aleph h.size h.system hu ht he') (q.minimum.2 hv)

theorem RectangleFloor.scale (q : RectangleFloor k K ρ τ) (h : CutRowData k μ G C)
    (hj : J.IsProper) (he : K.Le J) (hd : HeightDiverges J g)
    (hm : J.Eventually fun j => (j,g j+1) ∈ G ρ) :
    HasTrueCofinality (frame (pairedRow k g) J) (length ρ) := by
  have hr (j) : (pairedRow k g j).IsRegular := finStep_regular (h.aleph j) _
  apply tcf_of_all_extensions hr (fun j => (h.size j).trans (lt_finStep_succ _ _)) hj
  intro V hv hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed hr hv
  have hξ := (q.graph h hv (Ideal.le_trans he hl) (fun n => hl _ (hd n)) ht).2.2.mpr (hl _ hm)
  exact hξ ▸ ht

theorem RectangleFloor.off (q : RectangleFloor k K ρ τ) (h : CutRowData k μ G C)
    (hu : U.IsUltrafilterDual) (he : K.Le U) (hd : HeightDiverges U g)
    (hm : U.Eventually fun j => (j,g j+1) ∉ G ρ) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧ HasTrueCofinality (frame (pairedRow k g) U) (length ν) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k g)
    (fun j => finStep_regular (h.aleph j) _) hu
  obtain ⟨hl,hb,_⟩ := q.graph h hu he hd ht
  exact ⟨ν,hl.lt_of_ne (pairedRow_ne_of_avoid h.aleph h.size h.system hu ht hm).symm,hb,ht⟩

end InfinitaryCombinatorics.PCF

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

theorem RectangleFloor.domain (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (b : ℕ) :
    (K.localize (· ∈ (floorSites (G ρ) b))).IsProper := by
  obtain ⟨W,hw,he,ht⟩ := q.minimum.1
  have hh : W.Eventually (· ∈ (G ρ)) := (hw.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular h.aleph) (rowArray_progressive h.aleph h.size)
      (h.system.generates _) hw ht)
  rw [Ideal.localize_isProper_iff]
  intro hs
  exact (hw.pushforward Prod.fst).not_small_and_compl_small (· ∈ (floorSites (G ρ) b))
    ⟨rowRectangle.fst_le he _ hs,rowRectangle.project_hit he hh b⟩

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

/-!
# Hitting the minimum at every fast enough fixed height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.floor_ends (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hρ : ρ < c 0) :
    K.Eventually fun j => ∃ m : ℕ, ∀ n ≥ m, (j,n+1) ∉ G ρ := by
  obtain ⟨b,hb⟩ := p.station_first h hρ
  apply he
  refine slope_tail ⟨b,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := hb x hx
  refine ⟨a+u,fun n hn => ?_⟩
  simpa only [Nat.add_sub_of_le (show a ≤ n by omega)] using hu (n-a) (by omega)

theorem FirstGapLadder.floor_enters (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) :
    ∃ b, ∀ m ≥ b, K.Eventually fun j => (j,m+1) ∈ G (horizontalRow k 0 t) := by
  have ent : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∃ m, ∀ n ≥ m, fastStations e a j n ∈ G (horizontalRow k 0 t) :=
    heightSlab.descend fun V hv hl => ((p.slow_basis h hb).traps V hv hl).enter
  obtain ⟨b,hb'⟩ := ladder_test_tail ent
  refine ⟨a+b,fun m hm => he _ ?_⟩
  obtain ⟨u,hu⟩ := hb' (m-a) (by omega)
  apply slope_tail
  refine ⟨u,fun x hx => ?_⟩
  simpa only [fastStations,Function.leftInverse_invFun p.increasing.injective (m-a),
    Nat.add_sub_of_le (show a ≤ m by omega)] using hu x hx

theorem RectangleFloor.le_receiver (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hb : SlopeBlock k t a c) :
    ρ ≤ horizontalRow k 0 t := by
  obtain ⟨b,hb'⟩ := p.floor_enters h he hb
  have hn : ¬ (rowRectangle K).Small (· ∈ (G (horizontalRow k 0 t))) := by
    rintro ⟨n,hn⟩
    exact q.proper.not_eventually_false
      (K.eventually_mono (K.eventually_and hn (hb' (b+n) (by omega)))
        fun _ hh => hh.1 _ (by omega : n < b+n+1) hh.2)
  obtain ⟨W,hw,hl,hh⟩ := (SetIdeal.positive_iff_ultra (rowRectangle K) (G (horizontalRow k 0 t))).mp hn
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (rowArray_regular h.aleph) hw
  exact (q.minimum.2 (show ξ ∈ rectangleValues k K from ⟨W,hw,hl,ht⟩)).trans
    (h.system.tcf_le_of_mem hw ht hh)

end InfinitaryCombinatorics.PCF

/-!
# Exact scale on a wall and strict inequalities on its entire outer side
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- With right = true this is a last hit; with right = false, a first
late hit. Comparisons are readings at the same extending ultrafilter. -/
structure FloorWall (k : Point δ → Cardinal.{u}) (J : Ideal (Point δ))
    (ρ τ : Cardinal.{u}) (right : Bool) (g : Point δ → ℕ) : Prop where
  proper : J.IsProper
  diverges : HeightDiverges J g
  scale : HasTrueCofinality (frame (pairedRow k g) J) (length ρ)
  outside : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U → ∀ f : Point δ → ℕ,
    HeightDiverges U f → (U.Eventually fun j => if right then g j < f j else f j < g j) →
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧ HasTrueCofinality (frame (pairedRow k f) U) (length ν)

theorem FloorWall.read {right : Bool} (z : FloorWall k J ρ τ right g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : U.IsProper) (he : J.Le U) :
    HasTrueCofinality (frame (pairedRow k g) U) (length ρ) :=
  slope_extension (fun j => finStep_regular (hk j) _) z.proper hu he z.scale

theorem FloorWall.previous (z : FloorWall k J ρ τ false g)
    (hu : U.IsUltrafilterDual) (he : J.Le U) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j-1)) U) (length ν) := by
  refine z.outside U hu he (fun j => g j-1) (fun n => he _ ?_) (he _ ?_)
  · exact J.eventually_mono (z.diverges (n+1)) fun j hj => show n < g j-1 by omega
  exact J.eventually_mono (z.diverges 0) fun j hj => show g j-1 < g j by omega

theorem FloorWall.next (z : FloorWall k J ρ τ true g)
    (hu : U.IsUltrafilterDual) (he : J.Le U) :
    ∃ ν, ρ < ν ∧ ν ≤ τ ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ν) :=
  z.outside U hu he (fun j => g j+1)
    (fun n => he _ (J.eventually_mono (z.diverges n) fun _ hj => Nat.lt_succ_of_lt hj))
    (U.eventually_of_forall fun _ => Nat.lt_succ_self _)

theorem RectangleFloor.right_wall (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hj : J.IsProper) (he : K.Le J)
    (hd : HeightDiverges J g)
    (hh : J.Eventually fun j => (j,g j+1) ∈ G ρ ∧ ∀ m > g j, (j,m+1) ∉ G ρ) :
    FloorWall k J ρ τ true g := by
  refine ⟨hj,hd,q.scale h hj he hd (J.eventually_mono hh fun _ hx => hx.1),
    fun V hv hl f hf hg => ?_⟩
  apply q.off h hv (Ideal.le_trans he hl) hf
  exact V.eventually_mono (V.eventually_and
    (hl _ hh : V.Eventually fun j => (j,g j+1) ∈ G ρ ∧ ∀ m > g j, (j,m+1) ∉ G ρ) hg)
    fun _ hx => hx.1.2 _ hx.2

theorem RectangleFloor.left_wall (q : RectangleFloor k K ρ τ)
    (h : CutRowData k μ G C) (hj : J.IsProper) (he : K.Le J)
    (hd : HeightDiverges J f) {b : ℕ}
    (hh : J.Eventually fun j => (j,f j+1) ∈ G ρ ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ G ρ) :
    FloorWall k J ρ τ false f := by
  refine ⟨hj,hd,q.scale h hj he hd (J.eventually_mono hh fun _ hx => hx.1),
    fun V hv hl g hg hf => ?_⟩
  apply q.off h hv (Ideal.le_trans he hl) hg
  exact V.eventually_mono (V.eventually_and
    (hl _ hh : V.Eventually fun j => (j,f j+1) ∈ G ρ ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ G ρ)
    (V.eventually_and (hg b) hf)) fun _ hx => hx.1.2 _ hx.2.1.le hx.2.2

end InfinitaryCombinatorics.PCF

/-!
# Two opposite adjacent jumps at the same spectral floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

def FloorDip (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ)) (ρ τ : Cardinal.{u}) : Prop :=
  ∃ (R : Set (Point δ)) (f g : Point δ → ℕ), ¬ K.Small (· ∈ R) ∧
    ((K.localize (· ∈ R)).Eventually fun j => f j ≤ g j) ∧
    FloorWall k (K.localize (· ∈ R)) ρ τ false f ∧ FloorWall k (K.localize (· ∈ R)) ρ τ true g

/-- If the starting ideal is already dual to an ultrafilter, the two
walls hold on that very law, not an ultrafilter on some thinned ladder. -/
theorem FloorDip.same_law (z : FloorDip k U ρ τ) (hu : U.IsUltrafilterDual) :
    ∃ f g, (U.Eventually fun j => f j ≤ g j) ∧
      FloorWall k U ρ τ false f ∧ FloorWall k U ρ τ true g := by
  obtain ⟨R,f,g,hr,hfg,hf,hg⟩ := z
  have he : U.Eventually (· ∈ R) := (hu.small_or_compl_small _).resolve_left hr
  have eq : U.localize (· ∈ R) = U := by
    have h₁ : (U.localize (· ∈ R)).Le U := localize_le (fun _ h => h) he
    have h₂ := U.le_localize (· ∈ R)
    exact Ideal.ext fun T => ⟨h₁ T,h₂ T⟩
  rw [eq] at hfg hf hg
  exact ⟨f,g,hfg,hf,hg⟩

theorem RectangleFloor.dip (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hρ : ρ < horizontalRow k 0 t) :
    FloorDip k K ρ (c 0) := by
  obtain ⟨b,hb⟩ := p.floor_misses h he hρ
  let R := floorSites (G ρ) b
  let J := K.localize (· ∈ R)
  have hj : J.IsProper := q.domain h b
  have hl : K.Le J := K.le_localize (· ∈ R)
  have hm : J.Eventually (· ∈ R) := K.subset_small K.empty_small fun _ hh => hh.1 hh.2
  obtain ⟨f,hf,hh⟩ := first_floor_hit hm (fun m h' => hl _ (hb m h'))
  have hz := p.floor_ends h (Ideal.le_trans he hl) (hρ.trans_le p.large)
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G ρ) hz
    (J.eventually_mono hh fun _ hx => hx.1) hf
  refine ⟨R,f,g,(K.localize_isProper_iff (· ∈ R)).mp hj,?_,q.left_wall h hj hl hf hh,
    q.right_wall h hj hl hg hw⟩
  exact J.eventually_mono (J.eventually_and hh hw) fun j hx =>
    le_of_not_gt fun hn => hx.2.2 _ hn hx.1.1

theorem FloorDip.adjacent (z : FloorDip k U ρ τ) (hu : U.IsUltrafilterDual) :
    ∃ f g : Point δ → ℕ, HeightDiverges U f ∧ HeightDiverges U g ∧
      (U.Eventually fun j => f j ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k f) U) (length ρ) ∧
      HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
      ∃ ξ ζ, ρ < ξ ∧ ξ ≤ τ ∧ ρ < ζ ∧ ζ ≤ τ ∧
        HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
        HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ) := by
  obtain ⟨f,g,hle,hf,hg⟩ := z.same_law hu
  obtain ⟨ξ,hξ,hξ',ht⟩ := hf.previous hu (fun _ h => h)
  obtain ⟨ζ,hζ,hζ',ht'⟩ := hg.next hu (fun _ h => h)
  exact ⟨f,g,hf.diverges,hg.diverges,hle,hf.scale,hg.scale,ξ,ζ,hξ,hξ',hζ,hζ',ht,ht'⟩

end InfinitaryCombinatorics.PCF

/-!
# A genuine receiver value and every later height on the original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem RectangleFloor.receiver_wall (q : RectangleFloor k K (horizontalRow k 0 t) (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) (ht : horizontalRow k 0 t < c 0) :
    ∃ g, FloorWall k K (horizontalRow k 0 t) (c 0) true g := by
  have hf := p.floor_ends h he ht
  obtain ⟨b,hb'⟩ := p.floor_enters h he hb
  have hh (n : ℕ) : K.Eventually fun j => ∃ m ≥ n, (j,m+1) ∈ G (horizontalRow k 0 t) :=
    K.eventually_mono (hb' (max b n) (le_max_left _ _))
      fun _ h' => ⟨max b n,le_max_right _ _,h'⟩
  obtain ⟨f,hd,hm⟩ := divergent_graph_of_rectangular_hit hh hf
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre
    (D := fun j n => (j,n+1) ∈ G (horizontalRow k 0 t)) hf hm hd
  exact ⟨g,q.right_wall h q.proper (fun _ h' => h') hg hw⟩

/-- Three possible outcomes when the late readings lie in the receiving
omega block. The comparison on a prescribed ultrafilter is literal. -/
def WallAlternative (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (K : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ ρ, k i < ρ ∧ ρ < horizontalRow k 0 t ∧ RectangleFloor k K ρ τ ∧ FloorDip k K ρ τ) ∨
  (horizontalRow k 0 t = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∨
  (horizontalRow k 0 t < τ ∧ RectangleFloor k K (horizontalRow k 0 t) τ ∧
    ∃ g, FloorWall k K (horizontalRow k 0 t) τ true g)

theorem FirstGapLadder.walls (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) : WallAlternative k i t K (c 0) := by
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hk he
  rcases (q.le_receiver h p he hb).lt_or_eq with hl|hl
  · exact Or.inl ⟨ρ,hρ,hl,q,q.dip h p he hl⟩
  subst ρ
  rcases p.large.lt_or_eq with ht|ht
  · exact Or.inr (Or.inr ⟨ht,q,q.receiver_wall h p he hb ht⟩)
  exact Or.inr (Or.inl ⟨ht,q.full h ht⟩)

end InfinitaryCombinatorics.PCF

/-!
# What each fixed ultrafilter sees, including both immediately adjacent rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- In the first branch the two jumps can share a middle graph; an
inequality between the two middle heights is not assumed. -/
def AdjacentWalls (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ (ρ ξ ζ : Cardinal.{u}) (f g : Point δ → ℕ), k i < ρ ∧ ρ < horizontalRow k 0 t ∧
    ρ < ξ ∧ ξ ≤ τ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges U f ∧ HeightDiverges U g ∧
    (U.Eventually fun j => f j ≤ g j) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
    HasTrueCofinality (frame (pairedRow k f) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ)) ∨
  (horizontalRow k 0 t = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle U)) (length τ)) ∨
  (∃ (g : Point δ → ℕ) (ζ : Cardinal.{u}), horizontalRow k 0 t < ζ ∧ ζ ≤ τ ∧
    HeightDiverges U g ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length (horizontalRow k 0 t)) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ))

theorem WallAlternative.adjacent (z : WallAlternative k i t U τ)
    (hu : U.IsUltrafilterDual) : AdjacentWalls k i t U τ := by
  rcases z with ⟨ρ,hρ,hρ',_,hd⟩|hh|⟨_,_,g,hg⟩
  · obtain ⟨f,g,hf,hg,hfg,ht,ht',ξ,ζ,hξ,hξ',hζ,hζ',h₁,h₂⟩ := hd.adjacent hu
    exact Or.inl ⟨ρ,ξ,ζ,f,g,hρ,hρ',hξ,hξ',hζ,hζ',hf,hg,hfg,h₁,ht,ht',h₂⟩
  · exact Or.inr (Or.inl hh)
  obtain ⟨ζ,hζ,hζ',ht⟩ := hg.next hu (fun _ h => h)
  exact Or.inr (Or.inr ⟨g,ζ,hζ,hζ',hg.diverges,hg.scale,ht⟩)

theorem WallAlternative.endpoint (z : WallAlternative k i t K (horizontalRow k 0 t)) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length (horizontalRow k 0 t)) ∨
      ∃ ρ, k i < ρ ∧ ρ < horizontalRow k 0 t ∧ FloorDip k K ρ (horizontalRow k 0 t) := by
  rcases z with ⟨ρ,hρ,hρ',_,hd⟩|hh|hh
  · exact Or.inr ⟨ρ,hρ,hρ',hd⟩
  · exact Or.inl hh.2
  exact (lt_irrefl _ hh.1).elim

end InfinitaryCombinatorics.PCF

/-!
# Sh:805, Theorem 2.7: all prescribed laws at one stationary first-gap ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem FiniteRowClub.stationary_wall_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          (∀ m, (k (e m)).IsSingular) ∧
          (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          (c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c → SlopeBlock k t a c) ∧
          (SlopeBlock k t a c → SlopeAlternative k i t e a (c 0) ∧
            ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
              WallAlternative k i t K (c 0)) ∧
          (∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ∃ ρ, k i < ρ ∧ RectangleFloor k K ρ (c 0) ∧
              (ρ < horizontalRow k 0 t → FloorDip k K ρ (c 0)))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,_,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_,hsing,hr⟩
  refine ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,hl,
    ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩,
    hsing,hr,p.block_of_endpoint h hl,fun hbl => ⟨p.slopes h hbl,
      fun K hj hj' => p.walls h hs hj hj' hbl⟩,?_⟩
  intro K hj hj'
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hj hj'
  exact ⟨ρ,hρ,q,q.dip h p hj'⟩

end InfinitaryCombinatorics.PCF
