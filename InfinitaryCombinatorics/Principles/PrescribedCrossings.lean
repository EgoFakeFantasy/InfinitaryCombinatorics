import InfinitaryCombinatorics.Principles.MovingCrossing

/-!
# Prescribing nonaccumulation points across a family of guessing domains

The old crossing value is above the cell index. Lower it to that index
whenever the index is above the threshold. Now every point on a tail
occurs as the first crossing on a positive cell of every domain. The
enumerations are fixed before any requests for particular points.
-/

namespace InfinitaryCombinatorics.CrossingColors
open Set Cardinal PCF SetIdeal
universe u
variable {τ : Cardinal.{u}} {ι I K : Type u} [LinearOrder K] [SuccOrder K]
  [WellFoundedLT K] [NoMaxOrder K] {hc : Order.cof (Point τ) ≠ ℵ₀}
  {S : ι → Set (Point τ)} {f : Point τ → K → Point τ}
  {d : ι → K → I} {p : ι × Point τ → Set (Point τ)}

omit [WellFoundedLT K] in
/-- Use the original disjoint cells, simultaneously for every domain
and every point of a tail. At most one entry of each row is moved. -/
theorem all_crossings (h : CrossingColors hc S f d p) :
    ∃ (g : Point τ → K → Point τ) (a : Point τ), (∀ δ, OneChange (f δ) (g δ)) ∧
      (∀ δ, ClubEnumeration δ (f δ) → ClubEnumeration δ (g δ)) ∧
      ∀ r : ι × Point τ, a < r.2 → ∀ δ ∈ p r, FirstCrossing (g δ) δ a r.2 := by
  classical
  obtain ⟨a,e,high,eq⟩ := h.crossing
  have build (δ : Point τ) : ∃ g : K → Point τ,
      (ClubEnumeration δ (f δ) → ClubEnumeration δ g) ∧ OneChange (f δ) g ∧
      ∀ r : ι × Point τ, a < r.2 → δ ∈ p r → FirstCrossing g δ a r.2 := by
    by_cases occ : ∃ r : ι × Point τ, a < r.2 ∧ δ ∈ p r
    · obtain ⟨r,above,hr⟩ := occ
      have row := (h.guesses r.1).rows δ (h.sub _ hr)
      have old : FirstCrossing (f δ) δ a (e r) := by
        rw [eq] at hr
        exact hr.2
      obtain ⟨g,grow,moved,one⟩ := old.move row above (high r).2
      refine ⟨g,fun _ => grow,one,fun t _ ht => ?_⟩
      have same : t = r := by
        by_contra ne
        exact disjoint_left.mp (h.apart ne) ht hr
      rw [same]
      exact moved
    exact ⟨f δ,id,Or.inl rfl,fun r lt hr => (occ ⟨r,lt,hr⟩).elim⟩
  choose g rows one placed using build
  exact ⟨g,a,one,rows,fun r lt δ => placed δ r lt⟩

/-- The same rows and threshold work for every injective assignment
of higher points. Each new cell contains a positive old cell. -/
theorem prescribe (h : CrossingColors hc S f d p) (hk : Order.cof K ≠ ℵ₀) :
    ∃ (g : Point τ → K → Point τ) (a : Point τ), (∀ δ, OneChange (f δ) (g δ)) ∧
      (∀ δ, ClubEnumeration δ (f δ) → ClubEnumeration δ (g δ)) ∧
      ∀ x : ι × Point τ ↪ Point τ, (∀ r, a < x r ∧ r.2 < x r) →
        ∃ q : ι × Point τ → Set (Point τ), CrossingColors hc S g d q ∧
          ∀ r, q r = {δ ∈ S r.1 | FirstCrossing (g δ) δ a (x r)} := by
  obtain ⟨g,a,one,rows,placed⟩ := h.all_crossings
  refine ⟨g,a,one,rows,fun x above => ?_⟩
  let v (r : ι × Point τ) := (r.1,x r)
  let q (r : ι × Point τ) := {δ ∈ S r.1 | FirstCrossing (g δ) δ a (x r)}
  have contains (r : ι × Point τ) : p (v r) ⊆ q r :=
    fun δ m => ⟨h.sub (v r) m,placed (v r) (above r).1 δ m⟩
  have pos (r : ι × Point τ) : Positive (coloredGuessIdeal hc (S r.1) g (d r.1)) (q r) := by
    rw [coloredGuessIdeal.of_one_change hc hk one]
    intro bad
    apply h.positive (v r)
    exact (coloredGuessIdeal hc (S r.1) f (d r.1)).subset_small bad fun _ m => contains r m
  have guess (i : ι) := (h.guesses i).of_one_change hk rows one
  refine ⟨q,⟨guess,fun _ _ m => m.1,?_,pos,a,x,above,fun _ => rfl⟩,fun _ => rfl⟩
  intro r t ne
  exact disjoint_left.mpr fun _ m n => ne (x.injective (m.2.unique n.2))

/-- Each cell may designate its own cofinal set. The point chosen for
that cell is an isolated member of every row in it, with the same gap
on the left. Both guessing ideals are invariant by the one-change lemmas. -/
theorem prescribe_cofinal (h : CrossingColors hc S f d p) (ht : τ.IsRegular)
    (hk : Order.cof K ≠ ℵ₀) :
    ∃ (g : Point τ → K → Point τ) (a : Point τ), (∀ δ, OneChange (f δ) (g δ)) ∧
      (∀ δ, ClubEnumeration δ (f δ) → ClubEnumeration δ (g δ)) ∧
      ∀ T : ι × Point τ → Set (Point τ), (∀ r, IsCofinal (T r)) →
        ∃ (q : ι × Point τ → Set (Point τ)) (x : ι × Point τ ↪ Point τ),
          CrossingColors hc S g d q ∧ ∀ r, x r ∈ T r ∧ a < x r ∧ r.2 < x r ∧
            ∀ δ ∈ q r, x r ∈ range (g δ) ∧ x r ∉ PcfProject.StrictLimitPoints (range (g δ)) ∧
              Disjoint (range (g δ)) (Ico a (x r)) := by
  let := Cardinal.noMaxOrder ht.aleph0_le
  obtain ⟨g,a,one,rows,move⟩ := h.prescribe hk
  refine ⟨g,a,one,rows,fun T co => ?_⟩
  obtain ⟨_,e,_⟩ := h.crossing
  have size : #(ι × Point τ) ≤ τ := (mk_le_of_injective e.injective).trans_eq (mk_ord_toType τ)
  have cf : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  let R (r : ι × Point τ) := {b ∈ T r | a < b ∧ r.2 < b}
  have ample (r : ι × Point τ) : IsCofinal (R r) := by
    intro y
    obtain ⟨z,hz⟩ := exists_gt (max a r.2)
    obtain ⟨b,hb,le⟩ := co r (max y z)
    have big := hz.trans_le ((le_max_right y z).trans le)
    exact ⟨b,⟨hb,(le_max_left _ _).trans_lt big,(le_max_right _ _).trans_lt big⟩,
      (le_max_left _ _).trans le⟩
  have enough (r : ι × Point τ) : #(ι × Point τ) ≤ #(R r) :=
    size.trans (cf.ge.trans (Order.cof_le (ample r)))
  obtain ⟨x,inj,mem⟩ := distinct_representatives R enough
  obtain ⟨q,colors,eq⟩ := move ⟨x,inj⟩ (fun r => (mem r).2)
  refine ⟨q,⟨x,inj⟩,colors,fun r => ⟨(mem r).1,(mem r).2.1,(mem r).2.2,?_⟩⟩
  intro δ m
  have row := (colors.guesses r.1).rows δ (colors.sub r m)
  rw [eq] at m
  exact m.2.isolated row (mem r).2.1

/-- Prescribe the cofinality of the point and a club containing it,
independently on every cell, including at a direct successor. -/
theorem prescribe_cofinalities (h : CrossingColors hc S f d p) (ht : τ.IsRegular)
    (hk : Order.cof K ≠ ℵ₀) :
    ∃ (g : Point τ → K → Point τ) (a : Point τ), (∀ δ, OneChange (f δ) (g δ)) ∧
      (∀ δ, ClubEnumeration δ (f δ) → ClubEnumeration δ (g δ)) ∧
      ∀ ρ : ι × Point τ → Cardinal.{u}, (∀ r, (ρ r).IsRegular) → (∀ r, ρ r < τ) →
        ∀ D : ι × Point τ → Set (Point τ), (∀ r, IsClub (D r)) →
          ∃ (q : ι × Point τ → Set (Point τ)) (x : ι × Point τ ↪ Point τ),
            CrossingColors hc S g d q ∧ ∀ r, Order.cof (Iio (x r)) = ρ r ∧ x r ∈ D r ∧
              a < x r ∧ r.2 < x r ∧ ∀ δ ∈ q r, x r ∈ range (g δ) ∧
                x r ∉ PcfProject.StrictLimitPoints (range (g δ)) ∧
                Disjoint (range (g δ)) (Ico a (x r)) := by
  obtain ⟨g,a,one,rows,requests⟩ := h.prescribe_cofinal ht hk
  refine ⟨g,a,one,rows,fun ρ reg small D club => ?_⟩
  let T (r : ι × Point τ) := CofinalityPoints (Point τ) (ρ r) ∩ D r
  have co (r : ι × Point τ) : IsCofinal (T r) := by
    intro y
    exact ((cofinalityPoints_stationary (reg r) ht (small r)).inter_club
      (club r) hc) _ (PcfProject.isClub_Ici y)
  obtain ⟨q,x,colors,live⟩ := requests T co
  exact ⟨q,x,colors,fun r => ⟨(live r).1.1.2,(live r).1.2,(live r).2⟩⟩

end InfinitaryCombinatorics.CrossingColors
