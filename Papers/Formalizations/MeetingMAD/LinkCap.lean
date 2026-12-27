import Formalizations.MeetingMAD.Clique
import Formalizations.MeetingMAD.Cone

namespace Formalizations.MeetingMAD

open Set
universe v

abbrev VertexBank := ℕ → Finset ℕ
def Growing (V : VertexBank) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, K < (V n).card

def Subbank (U V : VertexBank) : Prop := ∀ n, U n ⊆ V n

noncomputable def linkMax (r : ℕ) (V : Finset ℕ) (H : Set (Finset ℕ)) : ℕ :=
  V.sup (fun x => cliqueRank r (forwardPool V x) (link x H))

theorem linkMax_mono (r : ℕ) (V : Finset ℕ) : Monotone (linkMax r V) := by
  intro A B hAB
  unfold linkMax
  apply Finset.sup_le_iff.mpr
  intro x hx
  have hl : link x A ⊆ link x B := fun e he => hAB he
  exact le_trans (cliqueRank_mono (Finset.Subset.refl _) hl)
    (Finset.le_sup (f := fun x => cliqueRank r (forwardPool V x) (link x B)) hx)

theorem link_le_linkMax {r : ℕ} {V : Finset ℕ} {H : Set (Finset ℕ)}
    {x : ℕ} (hx : x ∈ V) :
    cliqueRank r (forwardPool V x) (link x H) ≤ linkMax r V H :=
  Finset.le_sup (f := fun x => cliqueRank r (forwardPool V x) (link x H)) hx

theorem exists_cliqueRank_witness {r : ℕ} {V : Finset ℕ} {H : Set (Finset ℕ)}
    (h : 0 < cliqueRank r V H) :
    ∃ X ⊆ V, Clique r H X ∧ X.card = cliqueRank r V H := by
  classical
  have hne : (V.powerset.filter (Clique r H)).Nonempty := by
    unfold cliqueRank at h
    obtain ⟨X,hX,_⟩ := Finset.lt_sup_iff.mp h
    exact ⟨X,hX⟩
  obtain ⟨X,hX,hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨X,Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1,
    (Finset.mem_filter.mp hX).2,hcard.symm⟩

theorem linkMax_witness (r : ℕ) (V : Finset ℕ) (H : Set (Finset ℕ)) :
    ∃ X x, X ⊆ V ∧ X.card = linkMax r V H ∧
      (0 < X.card → x ∈ V ∧ X ⊆ forwardPool V x ∧ Clique r (link x H) X) := by
  classical
  by_cases hz : linkMax r V H = 0
  · exact ⟨∅,0,Finset.empty_subset _,by simp [hz],by simp⟩
  · have hv : V.Nonempty := by
      unfold linkMax at hz
      by_contra! hh
      rw [hh] at hz
      simp at hz
    obtain ⟨x,hx,hEq⟩ := Finset.exists_mem_eq_sup V hv
      (fun x => cliqueRank r (forwardPool V x) (link x H))
    have hpos : 0 < cliqueRank r (forwardPool V x) (link x H) := by
      change linkMax r V H = _ at hEq
      omega
    obtain ⟨X,hX,hcl,hcard⟩ := exists_cliqueRank_witness hpos
    exact ⟨X,x,hX.trans (forwardPool_subset _ _),hcard.trans hEq.symm,
      fun _ => ⟨hx,hX,hcl⟩⟩

/-- Uniform forward-link bounding by minimizing the outer clique cap
over all stronger cones and all growing subbanks. This is the single-anchor
cap-lowering argument, without a cardinal or CH assumption. -/
theorem cone_link_bound {P : Type v} [Preorder P] {r : ℕ} (hr : 0 < r)
    (hc : ChainUpper P) (φ : P → Bank (Finset ℕ))
    (hm : ∀ p q, p ≤ q → TailSubset (φ p) (φ q))
    (p₀ : P) (V₀ : VertexBank) (hg₀ : Growing V₀)
    (hs : ∀ q, p₀ ≤ q → Small (fun n => cliqueRank (r+1) (V₀ n)) (φ q)) :
    ∃ p, p₀ ≤ p ∧ ∃ V, Subbank V V₀ ∧ Growing V ∧
      ∃ L, ∀ q, p ≤ q → TailBound (fun n => linkMax r (V n)) (φ q) L := by
  classical
  let Q : ℕ → Prop := fun K => ∃ p, p₀ ≤ p ∧ ∃ V, Subbank V V₀ ∧ Growing V ∧
    ∀ q, p ≤ q → TailBound (fun n => cliqueRank (r+1) (V n)) (φ q) K
  have hQ : ∃ K, Q K := by
    obtain ⟨p,hp,K,hK⟩ := cone_uniform_bound (r := fun n => cliqueRank (r+1) (V₀ n))
      (fun n _ _ h => cliqueRank_mono (Finset.Subset.refl _) h) hc φ hm p₀ hs
    exact ⟨K,p,hp,V₀,fun _ => Finset.Subset.refl _,hg₀,hK⟩
  let K := Nat.find hQ
  obtain ⟨p,hp,V,hV,hg,hK⟩ := Nat.find_spec hQ
  have hKpos : 0 < K := by
    obtain ⟨N,hN⟩ := hK p le_rfl
    obtain ⟨n,hn,hcard⟩ := hg 0 N
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hcard
    have hcl : Clique (r+1) (φ p n) {x} := by
      intro e he hed
      have hle := Finset.card_le_card he
      simp at hle
      omega
    have hb := (card_le_cliqueRank (Finset.singleton_subset_iff.mpr hx) hcl)
    have hcap := hN n hn
    simp at hb
    exact lt_of_lt_of_le Nat.zero_lt_one (hb.trans hcap)
  by_cases hlinks : ∀ q, p ≤ q → Small (fun n => linkMax r (V n)) (φ q)
  · obtain ⟨q,hpq,L,hL⟩ :=
      cone_uniform_bound (fun n => linkMax_mono r (V n)) hc φ hm p hlinks
    exact ⟨q,hp.trans hpq,V,hV,hg,L,hL⟩
  · push Not at hlinks
    obtain ⟨q,hpq,hq⟩ := hlinks
    have hpos := (positive_iff_not_small _ _).2 hq
    choose X x hX hcard hw using (fun n => linkMax_witness r (V n) (φ q n))
    have hgX : Growing X := by
      intro k N
      obtain ⟨n,hn,hbig⟩ := hpos k N
      exact ⟨n,hn,by rw [hcard]; exact hbig⟩
    have hsmall : Q (K-1) := by
      refine ⟨q,hp.trans hpq,X,(fun n => (hX n).trans (hV n)),hgX,?_⟩
      intro u hqu
      obtain ⟨M,hM⟩ := hm q u hqu
      obtain ⟨N,hN⟩ := hK u (hpq.trans hqu)
      refine ⟨max M N,fun n hn => ?_⟩
      apply cliqueRank_le_iff.mpr
      intro T hTX hT
      by_contra! hlarge
      have hTpos : 0 < T.card := by omega
      have hXpos : 0 < (X n).card := lt_of_lt_of_le hTpos (Finset.card_le_card hTX)
      obtain ⟨hx,hXF,hcl⟩ := hw n hXpos
      have hnot : x n ∉ T := fun h => not_mem_forwardPool _ _ (hXF (hTX h))
      have hlink : Clique r (link (x n) (φ u n)) T :=
        (hcl.restrict hTX).mono (fun _ he => hM n (by omega) he)
      have haug := hT.augment hnot hlink
      have hinc : insert (x n) T ⊆ V n :=
        Finset.insert_subset hx (hTX.trans (hX n))
      have hbig := card_le_cliqueRank hinc haug
      rw [Finset.card_insert_of_notMem hnot] at hbig
      have hcap := hN n (by omega)
      change cliqueRank (r+1) (V n) (φ u n) ≤ K at hcap
      omega
    have hmin : K ≤ K-1 := Nat.find_min' hQ hsmall
    omega

end Formalizations.MeetingMAD