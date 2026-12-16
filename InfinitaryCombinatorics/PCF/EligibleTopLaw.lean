import InfinitaryCombinatorics.PCF.ObserverCommonProduct

/-!
# A single true value above μ, including the original terminal product modulo bounded sets
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- The same top value works for the original terminal product on E
and *every* eligible diverging raw array. This says nothing about
a cut of countable cofinality inside the diagram. -/
theorem ObserverAtlas.eligible_top (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hm : μ.IsSingular) (hco : ∀ ξ < μ, ∃ i, ξ < k i) (he : IsCofinal E) :
    letI := point_nonempty hd
    ∃ τ > μ, ObserverValue G H τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) (observerEnd E)) (length τ) ∧
      ∀ (I : Type u) (K : Ideal I) (e : I → Point δ) (v : I → ℕ),
        (∀ y, #I < rowArray k y) → K.IsProper →
        (K.Eventually fun a => e a ∈ terminalFloor k G E (v a)) →
        (∀ j, K.Eventually fun a => j < e a) → HeightDiverges K v →
        HasTrueCofinality (frame (fun a => finStep (k (e a)) (v a+1)) K) (length τ) ∧
        HasTrueCofinality (frame (fun a => horizontalRow k 0 (e a)) K) (length τ) := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨τ,ht⟩ := h.top_value hd h0 hp
  refine ⟨τ,ht.above h h0 hg hm hco,ht,?_,?_⟩
  · refine h.top_terminal (e := id) hd hu h0 hp hg hc hw ht
      (PeakReadings.point_size h0 hp) (observerEnd.proper he) ?_ ?_
    · exact ⟨Classical.arbitrary _,fun _ hj _ hn => hn hj⟩
    exact fun j => ⟨j,fun _ _ hj hn => hn hj⟩
  intro I K e v hs hK hx hci hv
  exact ⟨h.top_raw hd hu h0 hp hg hc hw ht hs hK hx hci hv,
    h.top_terminal hd hu h0 hp hg hc hw ht hs hK
      (K.eventually_mono hx fun _ hj => hj.1) hci⟩

end InfinitaryCombinatorics.PCF
