import InfinitaryCombinatorics.PCF.SharedCutValues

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

/-- X is chosen once after the whole countable T is specified.
The cofinality witnesses of its tail laws need not be the same. -/
def SharedCutFamily (k : Point δ → Cardinal.{u}) (E H : Set (Point δ)) (a : ℕ) : Prop :=
  ∀ T ⊆ H, T.Nonempty → T.Countable →
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ i ∈ T, ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ

theorem TracePlateau.shared_family (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hC : IsClub C)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a H, PcfProject.Stationary H ∧ H ⊆ StrictLimitPoints E ∧
      (∀ i ∈ H, Order.cof (Iio i) = ℵ₀) ∧ SharedCutFamily k E H a := by
  obtain ⟨p,_,a,ha,hs⟩ := q.shared_anchor h hC hd hf he hbad
  refine ⟨a,_,hs,fun _ hi => SharedCutAnchor.limit hi,
    fun _ hi => SharedCutAnchor.countable hi,?_⟩
  intro T ht hn htc
  obtain ⟨X,hX,hc',hl,hw'⟩ := shared_cut_support h ht hn htc
  refine ⟨X,hX,hc',hl,fun i hi U hu' => ?_⟩
  apply SharedCutAnchor.values (ht hi) h q ha hX hu'
  intro n hna
  exact hu'.eventually_off_finite
    ((hw' i hi n hna).subset fun _ hl' => ⟨hl'.1,not_not.mp hl'.2⟩)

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
