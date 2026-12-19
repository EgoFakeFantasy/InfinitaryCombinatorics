import InfinitaryCombinatorics.PCF.Sh805.CoherentJumpClub

/-!
# Terminal reflection and a uniform missing tail at one fixed anchor

All eventual finite heights of the anchor are handled by
the same cut law. For a missing terminal address, first fix
the anchor and only then choose its height threshold.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.terminal (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hl : γ < μ) (he : U.Eventually fun t => (t,0) ∈ B γ) :
    (j,0) ∈ B γ := by
  rw [← hB.closed γ]
  apply omegaStep_support (hk j) (rowArray_regular hk) (hw j) (r := fun n => (j,n+1))
    (fun _ => rfl)
  intro n
  refine ⟨max d n,le_max_right _ _,h _ γ hl ?_⟩
  exact U.eventually_mono (U.eventually_and hu.sites he) fun t ht =>
    hB.transitive _ (t,0) ht.2 (hC.tail t ht.1.1 _ (le_max_left _ _))

end InfinitaryCombinatorics.PCF

/-!
# Each sufficiently high row escapes on the anchored law

If a row value stayed below the indicated jump, its global
address would be at finite height m ≥ n over the cut. The
self-tail at i, reflection on the law and smoothness would
force the forbidden input address into the terminal generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem FullRowsOn.escapes (h : FullRowsOn k U i d τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : CutLaw C i U) :
    FullRowExit k C i d := by
  intro n hn
  obtain ⟨ν,_,ht,hv⟩ := h.2.2 n hn
  obtain ⟨ρ,hr,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  exact ⟨ν,⟨unique_tcf _ hρ ht ▸ hr,U,hu.ultra,hu.sites,hu.finalSeg,ht⟩,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# A common refinement of all stationary trace levels

Each level has stationary anchors. We intersect only clubs.
The anchor j is not required to come from any fixed level.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

/-- The inner law is allowed to vary with the pair, as is its threshold. -/
def TerraceReflection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C D : Set (Point δ)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, j < i →
    ∃ T ⊆ C, ∃ d, TracePlateau k μ B T d ∧ ∃ V, CutLaw T i V ∧ RowAnchor μ B j V

theorem TraceTerrace.reflected_club (h : TraceTerrace k μ B C P r)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : IsClub C) :
    ∃ D ⊆ C, IsClub D ∧ TerraceReflection k μ B C D := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose F hF hf using fun d => row_anchor_club hd hu hk hB
    (h.level d).stationary (h.level d).rows
  refine ⟨C ∩ ⋂ d, F d,inter_subset_left,hC.inter hcf (IsClub.iInter hcf hω hF),?_⟩
  intro i hi j hj hji
  obtain ⟨d,hd'⟩ := h.cover _ hj.1
  exact ⟨P d,h.below d,r d,h.level d,
    hf d i (mem_iInter.mp hi.2 d) j ⟨hd',mem_iInter.mp hj.2 d⟩ hji⟩

theorem FiniteRowClub.terrace_reflection (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A) :
    ∃ D ⊆ A, IsClub D ∧ ∃ B, JechSystem (rowArray k) B ∧ TerraceReflection k μ B A D := by
  obtain ⟨Y,hY,_,F,_,_,_,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  obtain ⟨Z,hZ,hz,hr⟩ := h.levels.reflected_club hd hu hk h.system h.ambient
  refine ⟨Z,hZ.trans hY,hz,F,h.system,?_⟩
  intro i hi j hj hji
  obtain ⟨S',hs,ht⟩ := hr i hi j hj hji
  exact ⟨S',hs.trans hY,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Reading the block index at just one original station

No common countable bound for the outer ultrafilter is used.
Only the finite positive row at its original input height is read.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem RowAnchor.screen_index (h : RowAnchor μ B j V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hT : TracePlateau k μ B T d)
    (hV : CutLaw T i V) (hτ : τ < μ)
    (hex : ∀ t, k i ≤ k t → finStep (k t) (n+1) ≤ τ →
      (j,n+1) ∈ B (finStep (k t) (n+1)) → omegaStep^[m] (k i) ≤ k t)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν))
    (hle : ν ≤ τ) :
    ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hν := hle.trans_lt hτ
  obtain ⟨t,ht⟩ := hT.rows n ν hν ⟨V,hV.ultra,fun hn =>
    (hV.ultra.small_iff_not_eventually _).mp hn
      (V.eventually_mono hV.sites fun _ hj => hj.1),hv⟩
  change finStep (k t) (n+1) = ν at ht
  have hlo := hV.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) hv
  have hti : k i ≤ k t := le_of_not_gt fun hti =>
    (finStep_lt hti hs (n+1)).not_ge (hlo.le.trans_eq ht.symm)
  exact ⟨t,hex t hti (ht.trans_le hle) (ht.symm ▸ h.at_value hk hp hB hV.ultra hv hν),ht⟩

end InfinitaryCombinatorics.PCF

/-!
# A genuine terminal value and an eventual disjunction for the same law

For every fixed block index m, almost all outer anchors have a
witness. Its terminal value can exceed the original defect.
When it does not, every sufficiently high input row has its
actual address at or beyond the m-th block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

/-- All row heights are read on V, as is the terminal value σ. -/
def ScreenedRows (k : Point δ → Cardinal.{u}) (i : Point δ)
    (τ σ : Cardinal.{u}) (m : ℕ) (V : Ideal (Point δ)) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ ν ≤ σ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) ∧
      (τ < ν ∨ (ν < τ ∧ ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν))

theorem RowAnchor.screened_rows (h : RowAnchor μ B j V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hT : TracePlateau k μ B T d)
    (hV : CutLaw T i V) (hτ : τ < μ)
    (hex : ∃ a : ℕ, ∀ n ≥ a, ∀ t, k i ≤ k t → finStep (k t) (n+1) ≤ τ →
      (j,n+1) ∈ B (finStep (k t) (n+1)) → omegaStep^[m] (k i) ≤ k t) :
    ∃ σ, ScreenedRows k i τ σ m V := by
  obtain ⟨σ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) hV.ultra
  obtain ⟨l,hl⟩ := bounded_finStep_height τ
  obtain ⟨a,ha⟩ := hex
  refine ⟨σ,ht,max d (max l a),fun n hn => ?_⟩
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => finStep_regular (hk t) n) hV.ultra
  refine ⟨ν,hT.pure_le_terminal hk hp hB hV ht ((le_max_left _ _).trans hn) hv,hv,?_⟩
  rcases lt_or_ge τ ν with hgt|hle
  · exact Or.inl hgt
  have hla := (le_max_right d (max l a)).trans hn
  obtain ⟨t,hlo,heq⟩ := h.screen_index hk hp hc hg hs hB hT hV hτ
    (ha n ((le_max_right _ _).trans hla)) hv hle
  exact Or.inr ⟨lt_of_le_of_ne hle (fun e =>
    hl n ((le_max_left _ _).trans hla) _ (heq.trans e)),t,hlo,heq⟩

end InfinitaryCombinatorics.PCF

/-!
# One anchor suffices to read all late rows beyond a fixed block

We use the actual outer law U, choose m first, and then an
anchor. The construction also works at countable cofinality.
It does not claim that V is U or that one V works for all m.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem TerraceReflection.screens (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (m : ℕ) :
    U.Eventually fun j => ∃ V, CutLaw C i V ∧ RowAnchor μ B j V ∧
      ∃ σ, ScreenedRows k i τ σ m V := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hs := hc.singular hg hlim hu (hk i)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hf := raw_height_trap h0 hp hw hB hU.ultra ht.value
  have he := hf.pure_iterate_exit (h0 i) h0 hw hτ ht.missing m
  apply U.eventually_mono (U.eventually_and hU.sites he)
  rintro j ⟨hj,hj'⟩
  obtain ⟨Y,hy,_,hl,V,hV,hjv⟩ := h i hi j hj.1 hj.2
  exact ⟨V,hV.enlarge hy,hjv,hjv.screened_rows h0 hp hc hg hs hB hl hV ht.below hj'⟩

theorem ScreenedRows.above_of_short (h : ScreenedRows k i τ σ m V)
    (hlt : τ ≤ omegaStep^[m] (k i)) :
    τ < σ ∧ ∃ a : ℕ, ∀ n ≥ a, ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) := by
  obtain ⟨a,ha⟩ := h.2
  have all (n) (hn : a ≤ n) : ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) := by
    obtain ⟨ν,hν,hv,he⟩ := ha _ hn
    refine ⟨ν,?_,hν,hv⟩
    rcases he with hx|⟨hx,t,ht,heq⟩
    · exact hx
    exact False.elim (hx.not_ge (((hlt.trans ht).trans (lt_finStep_succ _ _).le).trans_eq heq))
  obtain ⟨_,hlt',hle,_⟩ := all a le_rfl
  exact ⟨hlt'.trans_le hle,a,all⟩

end InfinitaryCombinatorics.PCF

/-!
# Unconditional alternative for a small missing value

Either it overtops the specified block or one inner law
overtops it simultaneously in the terminal row and all late
positive rows. Both values are genuine true cofinalities.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

def AllRowsAbove (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u})
    (V : Ideal (Point δ)) : Prop :=
  ∃ σ > τ, HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν)

theorem TerraceReflection.above (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (hlt : τ ≤ omegaSquareStep (k i)) :
    U.Eventually fun j => ∃ V, CutLaw C i V ∧ RowAnchor μ B j V ∧ AllRowsAbove k τ V := by
  have h0 (t) := (hu.trans (hk t)).le
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hω := (h0 i).trans_lt (hU.lower hc hg hlim (hc.singular hg hlim hu (hk i))
    (fun t => rowArray_regular h0 (t,0)) (base_lt_horizontalRow k 0) ht.value)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, τ ≤ omegaStep^[m] (k i) := by
    by_contra! hn
    let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
    have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
      (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω) (fun m => hn m.down)
    exact hlt.not_gt (lt_of_le_of_lt (ciSup_le fun n =>
      le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup)
  apply U.eventually_mono (h.screens hu hk hc hg hw hB hi hU ht m)
  rintro j ⟨W,hW,ha,σ,hs⟩
  obtain ⟨hl,hr⟩ := hs.above_of_short hm
  exact ⟨W,hW,ha,σ,hl,hs.1,hr⟩

theorem AllRowsAbove.not_top (h : AllRowsAbove k τ V) (hv : CutLaw E i V)
    (htop : PrefixTop k E i τ) : False := by
  obtain ⟨σ,hs,ht,_⟩ := h
  exact hs.not_ge (htop.2 _ (hv.on_prefix ht))

end InfinitaryCombinatorics.PCF

/-!
# The square bound without uncountable cofinality at a dominant cut

The comparison cap needs only be an upper bound on the wider
prefix; for a missing prefix maximum the cap is automatic.
In addition the high row labels are strictly below the cap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

def BlockRowsBelow (k : Point δ → Cardinal.{u}) (i : Point δ)
    (τ : Cardinal.{u}) (m : ℕ) (V : Ideal (Point δ)) : Prop :=
  ∃ σ ≤ τ, HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ t, omegaStep^[m] (k i) ≤ k t ∧
      finStep (k t) (n+1) < τ ∧ finStep (k t) (n+1) ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length (finStep (k t) (n+1)))

theorem ScreenedRows.below (h : ScreenedRows k i τ σ m V) (hle : σ ≤ τ) :
    BlockRowsBelow k i τ m V := by
  obtain ⟨a,ha⟩ := h.2
  refine ⟨σ,hle,h.1,a,fun n hn => ?_⟩
  obtain ⟨ν,hν,hv,he⟩ := ha _ hn
  obtain ⟨hl,t,ht,rfl⟩ := he.resolve_left (not_lt.mpr (hν.trans hle))
  exact ⟨t,ht,hl,hν,hv⟩

theorem TerraceReflection.prefix_square (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (hsub : C ⊆ E) (htop : PrefixTop k E i τ) :
    omegaSquareStep (k i) < τ ∧
      ∀ m : ℕ, U.Eventually fun j => ∃ V, CutLaw C i V ∧
        RowAnchor μ B j V ∧ BlockRowsBelow k i τ m V := by
  constructor
  · by_contra! hlt
    apply hU.ultra.1.not_eventually_false
    apply U.eventually_mono (h.above hu hk hc hg hw hB hi hU ht hlt)
    rintro j ⟨_,hV,_,ha⟩
    exact ha.not_top (hV.enlarge hsub) htop
  intro m
  apply U.eventually_mono (h.screens hu hk hc hg hw hB hi hU ht m)
  rintro j ⟨W,hW,ha,σ,hσ⟩
  exact ⟨W,hW,ha,hσ.below (htop.2 _ ((hW.enlarge hsub).on_prefix hσ.1))⟩

end InfinitaryCombinatorics.PCF

/-!
# A simultaneous refinement of the original dominant branch

Use exactly the same row generators. The auxiliary law is on
the wider trace R whose terminal spectrum has the cap. The
outer law is only asked to concentrate on the thinner trace.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem ReceiverData.reflect_subclub (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hR : IsClub R) (hsub : R ⊆ D) :
    ∃ T ⊆ R, IsClub T ∧ TerraceReflection k μ B R T := by
  have hs (i) (hi : i ∈ R) := hc.singular hg (h.limits _ (hsub hi)) hu (hk i)
  obtain ⟨_,_,hl⟩ := traceTerrace_of_club hd hu hk h.system hw hR hs
    (fun n ρ hρ hon => h.rows n ρ hρ (hon.mono (hsub.trans h.sub)))
  exact hl.reflected_club hd hu hk h.system hR

def SharpDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw T i U → TerminalDefect k μ U τ →
    omegaSquareStep (k i) < τ ∧
      ∀ m : ℕ, U.Eventually fun j => ∃ V, CutLaw R i V ∧
        RowAnchor μ B j V ∧ BlockRowsBelow k i τ m V

theorem DominantTrace.sharp (h : DominantTrace k μ B E R)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (hTR : T ⊆ R)
    (hT : IsClub T) (hr : TerraceReflection k μ B R T) : SharpDefects k μ B R T := by
  intro i U τ hU hτ
  have hi := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed hU.strict_limit
  exact hr.prefix_square hu hk hc hg hw hB hi hU hτ hRE
    (h i U τ (hU.enlarge hTR) hτ).2.1

end InfinitaryCombinatorics.PCF

/-!
# Persistent omissions or a strict ω² bound on all missing tail values

The wider trace and the subclub are chosen once, even for
countably cofinal cuts. This is a necessary alternative under
failure, not an unconditional proof of Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem FiniteRowClub.omissions_or_square (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ B D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ R ⊆ E, IsClub R ∧ DominantTrace k μ B E R ∧
          SeparatedDefects k μ R ∧ ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧
          PcfProject.Stationary {i ∈ T | ∃ U τ, CutLaw T i U ∧ TerminalDefect k μ U τ ∧
            PrefixTop k E i τ ∧ omegaSquareStep (k i) < τ}) := by
  obtain ⟨F,hF,S,B',P',r',f',h,ha⟩ :=
    hf.omissions_or_tops hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨F,hF,S,B',P',r',f',h,?_⟩
  rcases ha with hlo|⟨Y,hY,hy,Z,hZ,hz,hdom,hsep,_⟩
  · exact Or.inl hlo
  obtain ⟨W,hW,hc',hr⟩ :=
    h.reflect_subclub hd hu hk hg hc hw hz (hZ.trans hY)
  have hs := hdom.sharp hu hk hc hg hw h.system hZ hW hc' hr
  obtain ⟨Q,hQ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hc'
  refine Or.inr ⟨Y,hY,hy,Z,hZ,hz,hdom,hsep,W,hW,hc',hs,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hQ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hc'.dirSupClosed
    (strictLimitPoints_mono hQ hi),U,τ,hcut,hdef,(hdom _ _ _ (hcut.enlarge hW) hdef).2.1,
    (hs _ _ _ hcut hdef).1⟩

end InfinitaryCombinatorics.PCF
