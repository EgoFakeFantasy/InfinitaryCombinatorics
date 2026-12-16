import InfinitaryCombinatorics.PCF.InterleavedReturn

/-!
# Stationarily many original first-gap ladders carrying the same forward relay
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- The displaced addresses form a real ladder cofinal at the
same i. They need not lie in the owner's stationary source. -/
theorem InterleavedReturn.shifted_cut
    (p : InterleavedReturn k μ G T i t a R V L y g e f c b z) (n : ℕ) :
    StrictMono (g n ∘ f) ∧ (∀ m, g n (f m) < i) ∧
      ∀ l < i, ((Ideal.finiteSet ℕ).pushforward (g n ∘ f)).Eventually fun j => l < j := by
  have ht (m) := (p.between n m).1.trans_le (p.between n m).2.1
  refine ⟨strictMono_nat_of_lt_succ fun m => (p.between n m).2.2.trans (ht (m+1)),?_,?_⟩
  · intro m
    obtain ⟨r,hr⟩ := p.relay.sites (m+1)
    have h : f (m+1) < i := hr ▸ (show e r < i from (p.start.sites r).2)
    exact (p.between n m).2.2.trans h
  intro l hl
  have hm : (Ideal.finiteSet ℕ).Eventually fun m => l < f m :=
    p.relay.refinement _ (p.start.finalSeg l hl)
  exact (Ideal.finiteSet ℕ).eventually_mono hm fun m h => h.trans (ht m)

theorem FiniteRowClub.stationary_relay (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G)
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E d y q V L g T a R, C ⊆ S ∧ OrderedGap k μ G C E d y q V ∧
      GapReadings k μ G E y V L ∧ RelayAddresses k μ G E y L g ∧
      T ⊆ E ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints T | Order.cof (Iio i) = ℵ₀ ∧
        (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ t e f c b z,
        horizontalRow k 0 t < μ ∧ InterleavedReturn k μ G T i t a R V L y g e f c b z} := by
  have ha (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨C,hC,E,d,y,q,V,w⟩ := hf.stationary_gap_relay hd hu hk hg hc hw hG hS
  obtain ⟨L,hL⟩ := w.readings ha hp hg hc hw hG
  obtain ⟨g,hg'⟩ := hL.addresses w hg
  obtain ⟨T,hT,hs,hcl⟩ := gap_closed_owners hd hu w.stationary g
  obtain ⟨a,R,hi⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad hs
  refine ⟨C,E,d,y,q,V,L,g,T,a,R,hC,w,hL,hg',hT,hs,PcfProject.stationary_mono ?_ hi⟩
  rintro i ⟨hi,hc',hsi,hci,t,e,c,b,ht,p⟩
  obtain ⟨f,z,hz⟩ := p.relay w hL hg' hT hcl ha hp hw hG ht
  exact ⟨hi,hc',hsi,hci,t,e,f,c,b,z,ht,hz⟩

end InfinitaryCombinatorics.PCF
