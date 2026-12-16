import InfinitaryCombinatorics.PCF.Sh805.CommonFrechetReturn

/-!
# The low hat in Claim 2 cannot swallow a cofinal part of a higher finite row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- No local tcf or unique address is assumed. A hypothetical cofinal
part supplies its own tail law. The original global spectrum bound
gives a lower bound on that law, not its exact value. -/
theorem CutRowData.no_cofinal_low_hat (h : CutRowData k μ G C)
    (hm : τ < finStep (k i) (n+1)) :
    i ∉ StrictLimitPoints {j ∈ C | (j,n+1) ∈ G τ} := by
  intro hx
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  obtain ⟨K,hK⟩ := prefix_cut_exists hx
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => finStep_regular (h.aleph t) n) hK.ultra
  have hw := hK.enlarge (show {j ∈ C | (j,n+1) ∈ G τ} ⊆ C from fun _ x => x.1)
  have hlo := hw.pure h.singular h.aleph h.below h.continuous h.strict hl
    (h.continuous.singular h.strict hl h.uncountable (h.large i)) h.rows n hv
  have he : K.Eventually fun j => (j,n+1) ∈ G τ :=
    K.eventually_mono hK.sites fun _ x => x.1.2
  exact hm.not_ge (hlo.trans (pairedRow_le_of_generator h.aleph h.size h.system hK.ultra hv he))

theorem CutRowData.no_cofinal_earlier_row (h : CutRowData k μ G C)
    (hm : m < n+1) :
    i ∉ StrictLimitPoints {j ∈ C | (j,n+1) ∈ G (finStep (k i) m)} :=
  h.no_cofinal_low_hat (finStep_strictMono _ hm)

end InfinitaryCombinatorics.PCF

/-!
# The shared-cut lemma with one countable support and every original tail ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

theorem FiniteRowClub.shared_cut_family (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ E ⊆ S, PcfProject.Stationary E ∧ (∀ i ∈ E, (k i).IsSingular) ∧
      (∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) E ν →
        ν ∈ range (fun j => finStep (k j) (n+1))) ∧
      ∃ a H, PcfProject.Stationary H ∧ H ⊆ StrictLimitPoints E ∧
        (∀ i ∈ H, Order.cof (Iio i) = ℵ₀) ∧ SharedCutFamily k E H a := by
  obtain ⟨C,_,_,_,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  exact ⟨E,hE,q.stationary,q.singular,q.rows,q.shared_family h hd L.ambient hf he hbad⟩

end InfinitaryCombinatorics.PCF

/-!
# Force low endpoint cofinalities on the original filter, not only on product laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- Only cofinality of the supplied profile and its pointwise bound
are used. The ultra extension tests a putative positive set. The
conclusion is on the given ideal J. -/
theorem OmitsFirstBlock.low_profile (p : OmitsFirstBlock k Y i R)
    (ha : ∀ j, ℵ₀ ≤ k j) (hs : ∀ j ∈ Y, (k j).IsSingular)
    (hp : J.IsProper) (hy : J.Eventually (· ∈ Y)) (hf : ∀ l < i, J.Eventually fun j => l < j)
    (hb : ∀ j ∈ Y, j < i) (hr : R ≤ r)
    {v : Point δ → Cardinal.{u}} (hv : ∀ l, (v l).IsRegular)
    (hl : J.Eventually fun l => v l < finStep (k l) (n+1))
    (ht : HasTrueCofinality (frame v J) (length (finStep (k i) (r+1)))) :
    J.Eventually fun l => v l < k l := by
  classical
  by_contra hn
  obtain ⟨W,hw,hle,hg⟩ := (SetIdeal.positive_iff_ultra J {l | ¬ v l < k l}).mp hn
  have hu : CutLaw Y i W :=
    ⟨hw,hle _ (J.eventually_mono hy fun l h => ⟨h,hb l h⟩),fun l h => hle _ (hf l h)⟩
  let A (m : ℕ) (l : Point δ) := v l = finStep (k l) (m+1)
  have hx : W.Eventually fun l => ∃ m ∈ Finset.range n, A m l := by
    apply W.eventually_mono (W.eventually_and hg (hle _ (J.eventually_and hy hl)))
    intro l h
    have hlt := (le_of_not_gt h.1).lt_of_ne fun heq =>
      (hs l h.2.1).not_isRegular (heq.symm ▸ hv l)
    obtain ⟨m,hm⟩ := mem_finStep_interval hlt
      (Order.lt_succ_iff.mp (show v l < Order.succ (finStep (k l) n) from
        h.2.2.trans_eq (finStep_succ _ _)))
    exact ⟨m.val,Finset.mem_range.mpr m.isLt,hm⟩
  obtain ⟨m,_,hm⟩ := hw.exists_eventually_of_finset_cover (P := A) (Finset.range n) hx
  have hreg := finStep_regular (ha i) r
  apply p W hu m r hr
  apply tcf_of_eventual_eq hv (fun l => finStep_regular (ha l) m) hw.1 hreg hm
  obtain ⟨u,hinc,hco⟩ := (tcf_iff_strict_sequence hv hp hreg).mp ht
  refine (tcf_iff_strict_sequence hv hw.1 hreg).mpr ⟨u,fun _ _ hx => hle _ (hinc hx),fun y => ?_⟩
  obtain ⟨l,hh⟩ := hco y
  exact ⟨l,hle _ hh⟩

theorem OmitsFirstBlock.low_endpoint (p : OmitsFirstBlock k Y i R)
    (ha : ∀ j, ℵ₀ ≤ k j) (hs : ∀ j ∈ Y, (k j).IsSingular)
    (hp : J.IsProper) (hy : J.Eventually (· ∈ Y)) (hf : ∀ l < i, J.Eventually fun j => l < j)
    (hb : ∀ j ∈ Y, j < i) (hr : R ≤ r)
    {g : Point δ → Ordinal.{u}}
    (hl : J.Eventually fun l => (g l).cof < finStep (k l) (n+1))
    (ht : HasTrueCofinality (frame (endpointCofs g) J) (length (finStep (k i) (r+1)))) :
    J.Eventually fun l => (g l).cof < k l := by
  have hx : J.Eventually fun l => endpointCofs g l < finStep (k l) (n+1) := by
    apply J.eventually_mono hl
    intro l hh
    by_cases h : ℵ₀ ≤ (g l).cof
    · rwa [endpointCofs_actual h]
    rw [endpointCofs,cutValue,if_neg h,isRegular_aleph0.cof_ord]
    exact (ha l).trans_lt (lt_finStep_succ _ _)
  refine J.eventually_mono (p.low_profile ha hs hp hy hf hb hr (endpointCofs_regular g) hx ht)
    fun l hh => ?_
  by_cases h : ℵ₀ ≤ (g l).cof
  · rwa [endpointCofs_actual h] at hh
  exact (lt_of_not_ge h).trans_le (ha l)

end InfinitaryCombinatorics.PCF

/-!
# Retain all actual high reads on the chosen Fréchet laws and their proper extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem SharedCutSpine.inner_high (w : SharedCutSpine k E H T X i a P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hj : j ∈ range e) :
    FullRowsOn k (innerCutLaw x j) j a (L 0 j) := by
  have ht : j ∈ T := by
    obtain ⟨m,rfl⟩ := hj
    exact (w.outer m).1
  have u := w.inner j hj
  apply all_tail_to_frechet (c := fun n => L n j) (w.high _ (mem_insert_of_mem _ ht)) ha
    (Ideal.finiteSet_isProper.pushforward _) _ u.actual
  exact fun _ hU hle => ⟨hU,hle _ ((Ideal.finiteSet ℕ).eventually_of_forall u.sites),
    fun l hl => hle _ (u.finalSeg l hl)⟩

theorem SharedCutSpine.flat_high (w : SharedCutSpine k E H T X i a P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    FullRowsOn k J i a (c 0) := by
  have p := w.products ha
  exact all_tail_to_frechet (c := c) (w.high _ (mem_insert _ _)) ha hp
    (fun _ hu he => w.leaf_tail hu (fun _ h => he _ (hl _ h)))
    (fun n => horizontalRow_extension ha p.proper hp hl (p.flat n))

end InfinitaryCombinatorics.PCF

/-!
# Stationary shared cuts and genuine two-level leaves: the inner-high alternative
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem FiniteRowClub.stationary_shared_leaves (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ E ⊆ S, PcfProject.Stationary E ∧ (∀ i ∈ E, (k i).IsSingular) ∧
       ∃ a H G R, PcfProject.Stationary H ∧ SharedCutFamily k E H a ∧
         JechSystem (rowArray k) G ∧
         PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
           Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R} := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,Q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,H,hH,_,hc',w⟩ := Q.shared_family h hd L.ambient hf he hbad
  obtain ⟨R,hR⟩ := w.stationary_leaves h hd Q.singular hH hc'
  exact ⟨E,hE,Q.stationary,Q.singular,a,H,_,R,hH,w,h.system,hR⟩

end InfinitaryCombinatorics.PCF
