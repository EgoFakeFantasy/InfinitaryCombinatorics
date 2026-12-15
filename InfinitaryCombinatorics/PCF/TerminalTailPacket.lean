import InfinitaryCombinatorics.PCF.TailPacketReceiver

/-!
# True tail packets in both branches of the dominant alternative

The original law on the refined club is arbitrary. Its terminal
value is not replaced. The finite windows may be fixed before
choosing the reflected panel; the resulting countable cut does
not have to belong to the club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
def TailPacketsAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  ∃ G, TailWindow k B R i τ G ∧ FiniteRowPacket k (R ∩ Iio i) τ G ∧
    ∃ l Z, TailReceiver k i τ G l Z ∧ ∃ V b F y, ExactPanel k μ B R i U τ V b ∧
      PanelPacket k B R i U τ G V F y ∧ UniformPacketCut k y U Z (k l)

theorem PanelAt.tail_packets (h : PanelAt k μ B R i U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) : TailPacketsAt k μ B R i U τ := by
  letI : Nonempty (Point δ) := ⟨i⟩
  obtain ⟨G,hG⟩ := tailWindow_exists hk hp hB ht.below hu.strict_limit.1 hr
  obtain ⟨F,z,hf⟩ := finitePacketMap_exists hk hp hw hB ht.below (C := R ∩ Iio i)
    (fun n ρ hl ho => hr n ρ hl (ho.mono inter_subset_left))
  obtain ⟨V,b,hx,_⟩ := h
  obtain ⟨y,hy⟩ := hx.toTerminalPanel.packet hB ht.below hdom hG hf
  obtain ⟨l,Z,hrec,hcut⟩ := hy.receiver hk hp hg hc he hw hB hu ht hG hx
  exact ⟨G,hG,hy.finite_rows hk hp hw hB hu ht hG,l,Z,hrec,V,b,_,y,hx,hy,hcut⟩

theorem ReceiverData.tail_packets (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → TailPacketsAt k μ B R i U τ := by
  obtain ⟨T,ht,hT,hsh,hp⟩ := h.exact_panels hd hu hk hc hg he hw hdm hRE hED hR
  refine ⟨T,ht,hT,hsh,fun i U τ hU hv => ?_⟩
  have hr := hU.enlarge ht
  exact (hp i U τ hU hv).tail_packets (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hg hc he hw h.system hr hv
    (fun j hj => (hdm i U τ hr hv).1 j (hRE hj))
    (fun n ν hl ho => h.rows n ν hl (ho.mono (hRE.trans (hED.trans h.sub))))

end InfinitaryCombinatorics.PCF
