import Formalizations.MeetingMAD.SquareIdeal
import InfinitaryCombinatorics.Filters.Reductions

/-!
# Named finite-clique ideals and their concrete square-source reductions

The block ideal `K_r` is the ideal of sets of finite tagged r-edges whose
clique number is bounded uniformly across the blocks (up to finitely many
blocks).  All reductions below use the correct Katětov map direction.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

noncomputable section

def krDomain (r : ℕ) (n : ℕ) : Set (Finset ℕ) :=
  edgeDomain r (Finset.range n)

abbrev KrPoint (r : ℕ) := Tagged (krDomain r)

def krRank (r n : ℕ) : Set (Finset ℕ) → ℕ :=
  cliqueRank r (Finset.range n)

theorem krRank_mono (r n : ℕ) : Monotone (krRank r n) :=
  fun _ _ h => cliqueRank_mono (Finset.Subset.refl _) h

theorem clique_empty_bound (r : ℕ) (V : Finset ℕ) :
    cliqueRank r V ∅ ≤ r := by
  apply cliqueRank_le_iff.mpr
  intro U _ hU
  by_contra! hh
  obtain ⟨e,he,hr⟩ := Finset.exists_subset_card_eq hh.le
  exact hU e he hr

/-- The ideal law uses the full finite Ramsey theorem, not a rank
subadditivity assumption. -/
theorem clique_union_bound (r K L : ℕ) :
    ∃ M, ∀ (V : Finset ℕ) (H G : Set (Finset ℕ)),
      cliqueRank r V H ≤ K → cliqueRank r V G ≤ L →
      cliqueRank r V (H ∪ G) ≤ M := by
  classical
  obtain ⟨N,hN⟩ := finite_ramsey (γ := Bool) r (max K L + 1)
  refine ⟨N,?_⟩
  intro V H G hH hG
  apply cliqueRank_le_iff.mpr
  intro U hUV hU
  by_contra! h
  let col : Finset ℕ → Bool := fun e => decide (e ∈ H)
  obtain ⟨X,hXU,hcard,a,ha⟩ := hN U h.le col
  have hXV := hXU.trans hUV
  cases a with
  | false =>
    have hcl : Clique r G X := by
      intro e he hr
      rcases hU e (he.trans hXU) hr with hMem | hMem
      · have hc := ha e he hr
        simp [col,hMem] at hc
      · exact hMem
    have hc := (card_le_cliqueRank hXV hcl).trans hG
    omega
  | true =>
    have hcl : Clique r H X := by
      intro e he hr
      have hc := ha e he hr
      simpa [col] using hc
    have hc := (card_le_cliqueRank hXV hcl).trans hH
    omega

theorem krSmall_mono {r : ℕ} {A B : Bank (Finset ℕ)}
    (hAB : TailSubset A B) (hB : Small (krRank r) B) :
    Small (krRank r) A := by
  obtain ⟨N,hN⟩ := hAB
  obtain ⟨K,M,hM⟩ := hB
  refine ⟨K,max N M,fun n hn => ?_⟩
  exact (krRank_mono r n (hN n (by omega))).trans (hM n (by omega))

theorem krSmall_union {r : ℕ} {A B : Bank (Finset ℕ)}
    (hA : Small (krRank r) A) (hB : Small (krRank r) B) :
    Small (krRank r) (fun n => A n ∪ B n) := by
  obtain ⟨K,N,hN⟩ := hA
  obtain ⟨L,M,hM⟩ := hB
  obtain ⟨T,hT⟩ := clique_union_bound r K L
  exact ⟨T,max N M,fun n hn => hT _ _ _ (hN n (by omega)) (hM n (by omega))⟩

/-- The block clique ideal used in the receiver theorem. -/
def krIdeal (r : ℕ) : SetIdeal (KrPoint r) where
  Small S := Small (krRank r) (trace _ {x | S x})
  empty_small := by
    change Small (krRank r) (trace _ (∅ : Set (KrPoint r)))
    rw [trace_empty]
    exact ⟨r,0,fun n _ => clique_empty_bound r _⟩
  subset_small h hs := krSmall_mono ⟨0,fun _ _ => trace_mono (fun _ hx => hs _ hx) _⟩ h
  union_small := by
    intro A B hA hB
    change Small (krRank r) (trace _ ({x | A x} ∪ {x | B x}))
    rw [trace_union]
    exact krSmall_union hA hB

theorem krIdeal_proper (r : ℕ) : (krIdeal r).IsProper := by
  intro h
  change Small (krRank r) (trace _ Set.univ) at h
  rw [trace_univ] at h
  obtain ⟨K,N,hN⟩ := h
  let n := max (K+1) N
  have hn := hN n (le_max_right _ _)
  change cliqueRank r (Finset.range n) (edgeDomain r (Finset.range n)) ≤ K at hn
  rw [cliqueRank_full,Finset.card_range] at hn
  dsimp [n] at hn
  omega

theorem krIdeal_finite (r : ℕ) {S : Set (KrPoint r)} (hS : S.Finite) :
    (krIdeal r).Small (· ∈ S) := by
  change Small (krRank r) (trace _ S)
  obtain ⟨N,hN⟩ := finite_trace_empty hS
  refine ⟨r,N,fun n hn => ?_⟩
  rw [hN n hn]
  exact clique_empty_bound r _

theorem krDomain_finite (r n : ℕ) : (krDomain r n).Finite := by
  apply (Finset.range n).powerset.finite_toSet.subset
  exact fun _ hx => Finset.mem_powerset.mpr hx.1

/-- The actual finite-clique directed escape theorem for this set ideal. -/
theorem krIdeal_actual_escape (r : ℕ) (hr : 0 < r)
    (R : Set (KrPoint r)) (hR : ¬ (krIdeal r).Small (· ∈ R))
    (F : Set (Set (KrPoint r))) (hF : ActualDirected F)
    (hs : ∀ A ∈ F, (krIdeal r).Small (· ∈ A)) :
    ∃ S ⊆ R, ¬ (krIdeal r).Small (· ∈ S) ∧ ∀ A ∈ F, (S ∩ A).Finite := by
  exact actual_clique_robust_escape r hr (fun n => Finset.range n) R
    ((positive_iff_not_small _ _).2 hR) F hF hs |>.imp
      (fun S h => ⟨h.1,(positive_iff_not_small _ _).1 h.2.1,h.2.2⟩)

theorem squareFirst_mem (p : SquarePoint) (hn : 0 < p.val.1) :
    p.val.2.headD ∅ ∈ p.val.2 := by
  cases h : p.val.2 with
  | nil =>
    have hlen := p.property.1
    rw [h] at hlen
    simp at hlen
    omega
  | cons X A => simp [h]

/-- On a square leaf use the first r vertices of its first factor.
The early rows use one fixed legitimate r-edge in their target row. -/
noncomputable def squareToKr (r : ℕ) (hr : 0 < r) (p : SquarePoint) : KrPoint r := by
  let n := p.val.1
  by_cases h : r ≤ n
  · let X := p.val.2.headD ∅
    have hx := p.property.2 X (squareFirst_mem p (hr.trans_le h))
    have hs := takePart_spec X r (by rw [hx.1]; exact h)
    exact ⟨(2*n+r,takePart X r),⟨(hs.1.1.trans hx.2).trans
      (Finset.range_mono (by omega)),hs.2⟩⟩
  · exact ⟨(2*n+r,Finset.range r),⟨Finset.range_mono (by omega),Finset.card_range _⟩⟩

theorem squareToKr_tag (r : ℕ) (hr : 0 < r) (p : SquarePoint) :
    (squareToKr r hr p).val.1 = 2*p.val.1+r := by
  by_cases h : r ≤ p.val.1 <;> simp [squareToKr,h]

theorem squareToKr_edge (r : ℕ) (hr : 0 < r) (p : SquarePoint)
    (hn : r ≤ p.val.1) :
    (squareToKr r hr p).val.2 = takePart (p.val.2.headD ∅) r := by
  simp [squareToKr,hn]

/-- A positive square bank projects to arbitrarily large actual r-cliques
in the target disjoint blocks. -/
theorem squareToKr_positive (r : ℕ) (hr : 0 < r) (S : Set (SquarePoint))
    (hS : squareIdeal.Positive S) :
    (krIdeal r).Positive (squareToKr r hr '' S) := by
  classical
  intro hsmall
  change Small (krRank r) (trace _ (squareToKr r hr '' S)) at hsmall
  obtain ⟨K,N,hN⟩ := hsmall
  have hpos : SquarePositive (trace SquareDomain S) :=
    (squarePositive_iff_not_small _).2 hS
  obtain ⟨n,hn,m,hm,hSquare⟩ := hpos (max K r) N
  have hmr : r ≤ m := by omega
  obtain ⟨pools,hp,hcomp⟩ := hSquare.2
  have hp' : PartsSizes (List.replicate m (2*m)) pools := by simpa using hp
  obtain ⟨A,B,hA,hres,hunion,hbox⟩ := square_prefix_projection hmr hp' hcomp
  have hAsz : PartsSizes (List.replicate m m) A := by
    have hsz := hres.usable_size
    rw [hA] at hsz
    exact hsz
  have hsubsz : PartsSizes (List.replicate r m) (A.take r) := partsSizes_take hAsz hmr
  let U := A.headD ∅
  have hU : U.card = m := by
    have hmA : 0 < A.length := by rw [hA]; omega
    apply ((partsSizes_replicate_iff _ _ _).1 hAsz).2 U
    cases h : A with
    | nil => simp [h] at hmA
    | cons X Xs => simp [U,h]
  have hcl : Clique r (trace (krDomain r) (squareToKr r hr '' S) (2*n+r)) U := by
    intro e he hcard
    obtain ⟨l,rfl⟩ : ∃ l, r = l+1 := ⟨r-1,by omega⟩
    cases hA' : A with
    | nil => simp [hA'] at hA; omega
    | cons X As =>
      have hsz : PartsSizes (List.replicate l m) (As.take l) := by
        rw [hA'] at hsubsz
        exact hsubsz.2
      obtain ⟨tail,htail,htailSub⟩ := choose_subpools hsz hmr
      have heX : e ⊆ X := by simpa [U,hA'] using he
      have ht : BoxMember (List.replicate (l+1) (l+1)) (A.take (l+1)) (e::tail) := by
        rw [hA']
        exact ⟨⟨hcard,htail⟩,⟨heX,htailSub⟩⟩
      obtain ⟨leaf,hleaf,heq⟩ := hbox (e::tail) ht
      let p : SquarePoint := ⟨(n,leaf),hleaf.2⟩
      have hpS : p ∈ S := hleaf.1.choose_spec
      have hpn : l+1 ≤ p.val.1 := hmr.trans hSquare.1
      have hread : takePart (leaf.headD ∅) (l+1) = e := by
        have h := congrArg (fun L : BoxTuple => L.headD ∅) heq
        cases hleaf' : leaf with
        | nil => simp [hleaf',truncTuple] at h
                 have hlen := hleaf.2.1
                 change leaf.length = n at hlen
                 simp [hleaf'] at hlen
                 change l+1 ≤ n at hpn
                 omega
        | cons Y Ys => simpa [truncTuple,hleaf'] using h
      have hfedge : (squareToKr (l+1) hr p).val.2 = e :=
        (squareToKr_edge _ hr p hpn).trans hread
      have hftag : (squareToKr (l+1) hr p).val.1 = 2*n+(l+1) :=
        squareToKr_tag _ hr p
      let w := squareToKr (l+1) hr p
      have hw : w.val = (2*n+(l+1),e) := Prod.ext hftag hfedge
      have hlegal : e ∈ krDomain (l+1) (2*n+(l+1)) := by
        have h := w.property
        rw [hw] at h
        exact h
      refine ⟨hlegal,?_⟩
      have hew : (⟨(2*n+(l+1),e),hlegal⟩ : KrPoint (l+1)) = w :=
        Subtype.ext hw.symm
      rw [hew]
      exact ⟨p,hpS,rfl⟩
  have hUV : U ⊆ Finset.range (2*n+r) := by
    intro x hx
    have herase : r-1 ≤ (U.erase x).card := by
      have hc := Finset.card_erase_add_one hx
      omega
    obtain ⟨e,he,hec⟩ := Finset.exists_subset_card_eq herase
    let E := insert x e
    have hxnot : x ∉ e := fun hh => Finset.notMem_erase _ _ (he hh)
    have hEcard : E.card = r := by
      change (insert x e).card = r
      rw [Finset.card_insert_of_notMem hxnot,hec]
      omega
    have hEsub : E ⊆ U := Finset.insert_subset hx (he.trans (Finset.erase_subset _ _))
    have hed := hcl E hEsub hEcard
    exact hed.choose.1 (Finset.mem_insert_self _ _)
  have hbound := hN (2*n+r) (by omega)
  have hlarge := (card_le_cliqueRank hUV hcl).trans hbound
  rw [hU] at hlarge
  omega

theorem krIdeal_katetov_square (r : ℕ) (hr : 0 < r) :
    SetIdeal.Katetov (krIdeal r) squareIdeal := by
  refine ⟨squareToKr r hr,?_⟩
  intro S hS
  by_contra h
  have hp := squareToKr_positive r hr (squareToKr r hr ⁻¹' S) h
  exact hp ((krIdeal r).subset_small hS (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact hp))

end

end Formalizations.MeetingMAD



