import InfinitaryCombinatorics.PCF.ContinuousCuts

/-!
# Ladders closed under later requests on initial segments

First code long normal paths by their ends. Two paths to the same end
agree on a club of indices, which a shorter ladder can guess. The long
path built *after* the request anticipates every short ladder at once.

The resulting family, chosen before any requests, is useful for the
large-gap case of Shelah, Sh:420, Conclusion 1.7. It does not require
that all small subsets have a short enumeration.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {χ σ τ κ : Cardinal.{u}}

/-- Two normal paths of uncountable regular length to one cut agree
on a club, with the *same* indices. -/
theorem ContinuousCut.equalizer (ht : τ.IsRegular) (hu : ℵ₀ < τ)
    {f g : Point τ → Point κ} {q : Point κ}
    (hf : ContinuousCut f q) (hg : ContinuousCut g q) :
    ∃ E : Set (Point τ), IsClub E ∧ ∀ t ∈ E, f t = g t := by
  letI := point_nonempty ht
  letI := Cardinal.noMaxOrder ht.aleph0_le
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht hu
  have step (s) : ∃ u, f s < g u ∧ g s < f u := by
    obtain ⟨a,ha⟩ := hg.cofinal _ (hf.lt s)
    obtain ⟨b,hb⟩ := hf.cofinal _ (hg.lt s)
    exact ⟨max a b,ha.trans_le (hg.normal.monotone (le_max_left _ _)),
      hb.trans_le (hf.normal.monotone (le_max_right _ _))⟩
  choose k hk using step
  have hd := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular ht) (fun s => Ici (k s))
    (fun _ => PcfProject.isClub_Ici _)
  have hl := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point τ)) from
    fun s => ⟨s,mem_univ _,le_rfl⟩)
  refine ⟨_,hd.inter hn hl,fun t h => ?_⟩
  have ht' := isSuccLimit_of_mem_strictLimitPoints_univ h.2
  apply le_antisymm
  · apply hf.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht'
    rintro _ ⟨s,hs,rfl⟩
    exact (hk s).1.le.trans (hg.normal.monotone (h.1 s hs))
  · apply hg.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht'
    rintro _ ⟨s,hs,rfl⟩
    exact (hk s).2.le.trans (hf.normal.monotone (h.1 s hs))

/-- Extract a strictly increasing ladder from a large well-ordered set. -/
theorem ladder_in_set {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} (h : χ ≤ #S) :
    ∃ L : Point χ → X, StrictMono L ∧ ∀ i, L i ∈ S := by
  have ho : χ.ord ≤ Ordinal.type (α := S) (· < ·) :=
    Cardinal.ord_le.mpr (by rw [Ordinal.card_type]; exact h)
  let e (i : Point χ) : S := Ordinal.enum (· < ·)
    ⟨(Ordinal.ToType.mk.symm i).val,
      (mem_Iio.mp (Ordinal.ToType.mk.symm i).property).trans_le ho⟩
  refine ⟨fun i => (e i).val,fun i j hij => ?_,fun i => (e i).property⟩
  change e i < e j
  exact Ordinal.enum_lt_enum.mpr (Ordinal.ToType.mk.symm.strictMono hij)

/-- Thin the large-set club guess to ladders of a fixed order type. -/
theorem ordered_ladder_guess (hc : χ.IsRegular) (hs : σ.IsRegular)
    (ht : τ.IsRegular) (hcs : χ < σ) (hst : σ < τ) :
    ∃ L : Point τ → Point χ → Point τ, (∀ j, StrictMono (L j)) ∧
      ∀ D, IsClub D → ∃ j, ∀ i, L j i ∈ D := by
  obtain ⟨H,hH⟩ := large_club_guess hc hs ht hcs hst
  obtain ⟨d,hd,_⟩ := ladder_in_set (S := (univ : Set (Point τ)))
    (χ := χ) (by rw [mk_univ,Point,mk_ord_toType]; exact (hcs.trans hst).le)
  have step (j) : ∃ L : Point χ → Point τ,
      StrictMono L ∧ (χ ≤ #(H j) → ∀ i, L i ∈ H j) := by
    by_cases h : χ ≤ #(H j)
    · obtain ⟨L,hL,h'⟩ := ladder_in_set h
      exact ⟨L,hL,fun _ => h'⟩
    exact ⟨d,hd,fun h' => (h h').elim⟩
  choose L hL hsub using step
  refine ⟨L,hL,fun D hd => ?_⟩
  obtain ⟨j,hj,h'⟩ := hH D hd
  exact ⟨j,fun i => h' (hsub j hj i)⟩

/-- A family of κ many χ-ladders, fixed before F is known. For any F
one ladder already answers every request on its own past and current
point, strictly before the next point. Here χ < σ < τ < κ are regular.
No closure under arbitrary small powers is assumed. -/
theorem history_ladders (hc : χ.IsRegular) (hs : σ.IsRegular)
    (ht : τ.IsRegular) (hk : κ.IsRegular) (hcs : χ < σ) (hst : σ < τ) (htk : τ < κ) :
    ∃ p : Point κ × Point τ → Point χ → Point κ, (∀ j, StrictMono (p j)) ∧
      ∀ F : Set (Point κ) → Point κ → Point κ, ∃ j,
        ∀ s t, s < t → F (p j '' Iio s) (p j s) < p j t := by
  classical
  obtain ⟨L,hL,hguess⟩ := ordered_ladder_guess hc hs ht hcs hst
  obtain ⟨d,hd,_⟩ := ladder_in_set (S := (univ : Set (Point κ)))
    (χ := τ) (by rw [mk_univ,Point,mk_ord_toType]; exact htk.le)
  have sel (q : Point κ) : ∃ b : Point τ → Point κ, StrictMono b ∧
      ((∃ r : Point τ → Point κ, ContinuousCut r q) → ContinuousCut b q) := by
    by_cases h : ∃ r : Point τ → Point κ, ContinuousCut r q
    · exact ⟨h.choose,h.choose_spec.normal.strictMono,fun _ => h.choose_spec⟩
    exact ⟨d,hd,fun h' => (h h').elim⟩
  choose b hb hcut using sel
  refine ⟨fun j => b j.1 ∘ L j.2,fun j => (hb j.1).comp (hL j.2),fun F => ?_⟩
  have hsmall : #(Point τ × Point χ) < κ := by
    simp only [mk_prod,lift_id,Point,mk_ord_toType]
    exact (mul_le_of_le ht.aleph0_le le_rfl (hcs.trans hst).le).trans_lt htk
  let past (u : Point τ) (v : Iio u → Point κ) (j : Point τ × Point χ) :=
    {x | ∃ i < j.2, ∃ h : L j.1 i < u, v ⟨L j.1 i,h⟩ = x}
  obtain ⟨i₀⟩ := point_nonempty ht
  let a : Point τ → Cardinal.{u} := fun _ => κ
  let G (u : Point τ) (v : Iio u → Section a) (x : Section a) : Section a := fun _ =>
    (strict_bound hk hsmall (fun j => F (past u (fun z => v z i₀) j) (x i₀))).choose
  obtain ⟨r,c,hr,hG⟩ := continuous_history (a := a) (fun _ => hk) ht (fun _ => htk) G
  obtain ⟨E,hE,he⟩ := (hr i₀).equalizer ht (hs.aleph0_le.trans_lt hst)
    (hcut (c i₀) ⟨_,hr i₀⟩)
  obtain ⟨j,hj⟩ := hguess E hE
  have eq : b (c i₀) ∘ L j = fun s => r (L j s) i₀ :=
    funext fun s => (he _ (hj s)).symm
  refine ⟨(c i₀,j),?_⟩
  dsimp only
  rw [eq]
  intro s t hst'
  let u := L j s
  have hp : (fun i => r (L j i) i₀) '' Iio s =
      past u (fun z => r z.val i₀) (j,s) := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi,hL j hi,rfl⟩
    · rintro ⟨i,hi,_,rfl⟩
      exact ⟨i,hi,rfl⟩
  rw [hp]
  exact ((strict_bound hk hsmall (fun m =>
    F (past u (fun z => r z.val i₀) m) (r u i₀))).choose_spec (j,s)).trans
    (hG u _ (hL j hst') i₀)

/-- A request can be met with the supremum in any prescribed club.
The *same* family works for all requests and all clubs. -/
theorem history_ladders_club (hc : χ.IsRegular) (hs : σ.IsRegular)
    (ht : τ.IsRegular) (hk : κ.IsRegular) (hcs : χ < σ) (hst : σ < τ) (htk : τ < κ) :
    ∃ p : Point κ × Point τ → Point χ → Point κ, (∀ j, StrictMono (p j)) ∧
      ∀ (F : Set (Point κ) → Point κ → Point κ) (D : Set (Point κ)), IsClub D →
        ∃ j z, z ∈ D ∧ Order.cof (Iio z) = χ ∧
          (∀ s, p j s < z) ∧ z ∈ StrictLimitPoints (range (p j)) ∧
          ∀ s, F (p j '' Iio s) (p j s) < z := by
  letI := point_nonempty hk
  letI := point_nonempty hc
  letI := Cardinal.noMaxOrder hc.aleph0_le
  letI := WellFoundedLT.toOrderBot (Point κ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point κ)
  obtain ⟨p,hp,h⟩ := history_ladders hc hs ht hk hcs hst htk
  refine ⟨p,hp,fun F D hd => ?_⟩
  choose next hx hn using hd.isCofinal
  obtain ⟨j,hj⟩ := h (fun A x => max (F A x) (next x))
  obtain ⟨b,hb⟩ := strict_bound hk ((mk_ord_toType _).trans_lt ((hcs.trans hst).trans htk)) (p j)
  have hb' : BddAbove (range (p j)) := ⟨b,forall_mem_range.mpr fun i => (hb i).le⟩
  let z := sSup (range (p j))
  obtain ⟨hz,hco⟩ := sup_cofinality hc (hp j) hb'
  have hm (s) : max (F (p j '' Iio s) (p j s)) (next (p j s)) < z := by
    obtain ⟨t,ht⟩ := exists_gt s
    exact (hj s t ht).trans (hz t)
  have hl : z ∈ StrictLimitPoints (range (p j)) := by
    obtain ⟨s⟩ := point_nonempty hc
    refine ⟨⟨_,hz s⟩,fun x h => ?_⟩
    obtain ⟨_,⟨t,rfl⟩,h⟩ := (lt_csSup_iff hb' (range_nonempty (p j))).mp h
    exact ⟨_,mem_range_self t,h,hz t⟩
  refine ⟨j,z,?_,hco,hz,hl,fun s => (le_max_left _ _).trans_lt (hm s)⟩
  apply strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
  refine ⟨hl.1,fun x h => ?_⟩
  obtain ⟨_,⟨t,rfl⟩,h',_⟩ := hl.2 x h
  exact ⟨_,hx (p j t),h'.trans_le (hn _),(le_max_right _ _).trans_lt (hm t)⟩

end InfinitaryCombinatorics.PCF
