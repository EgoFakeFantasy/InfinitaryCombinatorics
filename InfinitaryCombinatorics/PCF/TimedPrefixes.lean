import InfinitaryCombinatorics.PCF.TimedGuessing
import InfinitaryCombinatorics.PCF.CoherentApproach

/-!
# Coding short cofinal rows by their bounded cuts

The entry at position p selects the point of rank p in a row. Agreement
below a cut therefore preserves all entries whose values lie below it.
Only cuts at proper accumulation points are needed.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
universe u
variable {ν : Cardinal.{u}} {γ : Point ν} {A : Point ν → Set (Point ν)}

/-- A global list of bounded prefixes suffices at a request. The
cofinal map may repeat values and its domain can have any uncountable
cofinality. Only the prefixes of this map need to occur early. -/
theorem early_of_bounded_prefixes {E : Point ν → Point ν → Set (Point ν)}
    {ζ : Point ν} (lt : ζ < γ) (e : Iio ζ → Iio γ) (cof : IsCofinal (range e))
    (high : ℵ₀ < Order.cof (Iio ζ))
    (cuts : ∀ y : Iio ζ, ∃ ξ < γ, ∀ p < y, (e p).val ∈ E ξ p.val) :
    EarlyApproximation E γ := by
  refine ⟨ζ,lt,e,cof,?_⟩
  intro T cnt
  have bounded : ¬ IsCofinal T :=
    fun h => (cnt.le_aleph0.trans_lt high).not_ge (Order.cof_le h)
  obtain ⟨y,hy⟩ := not_isCofinal_iff.mp bounded
  obtain ⟨ξ,hξ,hit⟩ := cuts y
  exact ⟨ξ,hξ,fun p hp => hit p (hy p hp)⟩

/-- Position p in the enumeration of each row of A, empty when absent. -/
noncomputable def rankEntries (A : Point ν → Set (Point ν)) (ξ p : Point ν) : Set (Point ν) :=
  rowTrace (A ξ) ({p} : Set (Point ν))

private theorem rank_of_entry {S : Set (Point ν)} (x : S) :
    typein LT.lt x = typeLT (S ∩ Iio x.val : Set (Point ν)) := by
  have mem : x.val ∈ rowTrace S ({x} : Set S) :=
    (rowTrace_mem (OrderIso.refl S) x).mpr (mem_singleton _)
  obtain ⟨_,p,hp,eq⟩ := mem
  rwa [mem_singleton_iff.mp hp] at eq

theorem rankEntries_subsingleton (A : Point ν → Set (Point ν)) (ξ p : Point ν) :
    (rankEntries A ξ p).Subsingleton := by
  rintro x ⟨hx,i,hi,rx⟩ y ⟨hy,j,hj,ry⟩
  rw [mem_singleton_iff.mp hi] at rx
  rw [mem_singleton_iff.mp hj] at ry
  let u : A ξ := ⟨x,hx⟩
  let v : A ξ := ⟨y,hy⟩
  have eq : u = v := typein_injective LT.lt
    ((rank_of_entry u).trans (rx.symm.trans (ry.trans (rank_of_entry v).symm)))
  exact congrArg Subtype.val eq

theorem rankEntries_width (A : Point ν → Set (Point ν)) (ξ p : Point ν) :
    #(rankEntries A ξ p) ≤ ℵ₁ :=
  (mk_le_one_iff_set_subsingleton.mpr (rankEntries_subsingleton A ξ p)).trans
    (one_lt_aleph0.trans aleph0_lt_aleph_one).le

/-- A short cofinal row can have arbitrary order type below γ.
The agreeing row may be longer than the requested cut. -/
theorem early_of_cofinal_cuts {S : Set (Point ν)}
    (high : ℵ₀ < Order.cof (Iio γ)) (cof : ShelahGuessing.CofinalIn S γ)
    (short : typeLT S < typeLT (Iio γ))
    (cuts : ∀ y < γ, y ∈ StrictLimitPoints S →
      ∃ ξ < γ, A ξ ∩ Iio y = S ∩ Iio y) :
    EarlyApproximation (rankEntries A) γ := by
  have lt := short.trans_le (Ordinal.type_set_le (Iio γ))
  obtain ⟨ζ,hζ⟩ := typein_surj _ lt
  have early : ζ < γ := (typein_lt_typein _).mp (hζ.trans_lt short)
  have atPos (p : Iio ζ) : ∃ x : S, typein LT.lt x = typein LT.lt p.val :=
    typein_surj _ (((typein_lt_typein _).mpr (show p.val < ζ from p.property)).trans_eq hζ)
  choose f hf using atPos
  have onto (x : S) : ∃ p, f p = x := by
    obtain ⟨p,hp⟩ := typein_surj _ ((typein_lt_type _ x).trans_le (Ordinal.type_set_le S))
    have l : p < ζ := (typein_lt_typein _).mp
      (hp.trans_lt ((typein_lt_type _ x).trans_eq hζ.symm))
    exact ⟨⟨p,l⟩,typein_injective _ ((hf ⟨p,l⟩).trans hp)⟩
  let e (p : Iio ζ) : Iio γ := ⟨(f p).val,cof.1 (f p).property⟩
  have co : IsCofinal (range e) := by
    intro x
    obtain ⟨y,hy,l,_⟩ := cof.2.2 _ x.property
    obtain ⟨p,hp⟩ := onto ⟨y,hy⟩
    refine ⟨_,mem_range_self p,?_⟩
    change x.val ≤ (f p).val
    rw [hp]
    exact l.le
  refine ⟨ζ,early,e,co,?_⟩
  intro T cnt
  let g (p : Iio ζ) := (e p).val
  have sub : g '' T ⊆ S := image_subset_iff.mpr fun p _ => (f p).property
  obtain ⟨j,hj,bd⟩ := cof.bound sub ((cnt.image g).le_aleph0.trans_lt high)
  obtain ⟨y,acc,jy,yg⟩ := ShelahGuessing.acc_between cof.2 high hj
  obtain ⟨ξ,hξ,eq⟩ := cuts y yg acc
  refine ⟨ξ,hξ,?_⟩
  intro p hp
  have below : (e p).val < y := (mem_Iio.mp (bd (mem_image_of_mem g hp))).trans jy
  have loc : (e p).val ∈ rowTrace (A ξ ∩ Iio y) ({p.val} : Set (Point ν)) := by
    rw [eq,rowTrace_cut]
    exact ⟨⟨(f p).property,p.val,mem_singleton _,(hf p).symm.trans (rank_of_entry (f p))⟩,below⟩
  rw [rowTrace_cut] at loc
  exact loc.1

theorem Approachable.early (h : Approachable A γ)
    (high : ℵ₀ < Order.cof (Iio γ)) (short : (Order.cof (Iio γ)).ord < typeLT (Iio γ)) :
    EarlyApproximation (rankEntries A) γ := by
  obtain ⟨S,sub,cof,ord,cuts⟩ := h
  refine early_of_cofinal_cuts high ⟨sub,cof⟩ (ord.trans_lt short) ?_
  intro y hy _
  obtain ⟨ξ,hξ,eq⟩ := cuts y hy
  exact ⟨ξ,hξ,by rw [eq,inter_assoc,inter_self]⟩

theorem IsApproachSystem.early (h : IsApproachSystem A)
    (high : ℵ₀ < Order.cof (Iio γ)) (cof : γ ∈ StrictLimitPoints (A γ))
    (short : typeLT (A γ) < typeLT (Iio γ)) :
    EarlyApproximation (rankEntries A) γ := by
  refine early_of_cofinal_cuts high ⟨(h γ).1,cof⟩ short ?_
  intro y hy _
  obtain ⟨ξ,hξ,_,eq⟩ := h.read_cut cof hy
  exact ⟨ξ,hξ,eq⟩

theorem early_of_coherent_clubs (h : CoherentClubs A)
    (high : ℵ₀ < Order.cof (Iio γ)) (short : typeLT (A γ) < typeLT (Iio γ)) :
    EarlyApproximation (rankEntries A) γ := by
  have lim := ShelahGuessing.limit_of_cof high.le
  obtain ⟨sub,cof,_⟩ := h.1 γ lim
  refine early_of_cofinal_cuts high ⟨sub,cof⟩ short ?_
  intro y hy acc
  exact ⟨y,hy,by rw [h.2 γ lim y hy acc,inter_assoc,inter_self]⟩

end InfinitaryCombinatorics.PCF
