import InfinitaryCombinatorics.PCF.PacketTailIdeal

/-!
# Transferring packet labels through one and the same cut law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.select (h : StationaryPackets k B E S p q ε)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i) (n : ℕ) :
    ∃ m ≥ p n, m ≤ q n ∧ U.Eventually fun t => (j,p n+1) ∈ B (finStep (k t) (m+1)) := by
  obtain ⟨m,hm,he⟩ := (hU n).ultra.exists_eventually_of_finset_cover
    (P := fun m t => (j,p n+1) ∈ B (finStep (k t) (m+1))) (Finset.Icc (p n) (q n))
      (U.eventually_mono (U.eventually_and (hU n).sites ((hU n).finalSeg j hji)) (by
        intro t ht
        obtain ⟨m,hm,hm',hx⟩ := h.packet n t ht.1.1 j hj.1 hj.2 ht.2
        exact ⟨m,Finset.mem_Icc.mpr ⟨hm,hm'⟩,hx⟩))
  exact ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,he⟩

theorem StationaryPackets.capture (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (hU : ∀ n, CutLaw (S n) i U) (hj : j ∈ E ∩ Ioi ε) (hji : j < i)
    (ht : ∀ m ≥ d, U.Eventually fun t => (t,m+1) ∈ B τ) : (j,0) ∈ B τ := by
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B τ) ⊆ _)
  apply omegaStep_support (hk j) (rowArray_regular hk) (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro n
  let b := max d n
  obtain ⟨m,hm,_,he⟩ := h.select hU hj hji b
  refine ⟨p b,(le_max_right d n).trans (h.rise b),?_⟩
  have hl := ht m (((le_max_left d n).trans (h.rise b)).trans hm)
  by_contra hno
  exact (hU 0).ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and he hl) fun t h' =>
      hno (hB.transitive τ (t,m+1) h'.2 h'.1))

theorem StationaryPackets.maximum (h : StationaryPackets k B E S p q ε)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k (E ∩ Ioi ε) i τ := by
  have hu := (hU 0).enlarge (h.sub 0)
  have hcut : CutLaw (E ∩ Ioi ε) i U :=
    ⟨hu.ultra,U.eventually_mono (U.eventually_and hu.sites (hu.finalSeg ε hi))
      (fun _ hj => ⟨⟨hj.1.1,hj.2⟩,hj.1.2⟩),hu.finalSeg⟩
  have hv := terminal_generator_large hk hp hB hu.ultra ht
  refine hcut.prefix_top hk hp hB ht fun j hj hji =>
    h.capture (d := d) hk hw hB hU hj hji fun m hm => ?_
  exact U.eventually_mono (U.eventually_and (hU 0).sites hv) fun t ht' =>
    hB.transitive τ (t,0) ht'.2 (hP.tail t (hs ht'.1.1) m hm)

end InfinitaryCombinatorics.PCF
