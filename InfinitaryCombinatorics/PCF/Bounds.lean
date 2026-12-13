import InfinitaryCombinatorics.PCF.Indexed

namespace InfinitaryCombinatorics.PCF
open Set Cardinal PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {κ : Cardinal.{u}}

/-- A family smaller than the cofinality misses a strict final segment. -/
theorem strict_bound {ι : Type u} (hκ : κ.IsRegular) (h : #ι < κ) (d : ι → Point κ) :
    ∃ b, ∀ i, d i < b := by
  by_contra! hn
  have hc : IsCofinal (range d) := by
    intro b
    obtain ⟨i, hi⟩ := hn b
    exact ⟨d i, mem_range_self i, hi⟩
  have hle := (Order.cof_le hc).trans mk_range_le
  rw [show Order.cof (Point κ) = κ from (Ordinal.cof_toType _).trans hκ.cof_ord] at hle
  exact h.not_ge hle

/-- Simultaneous strict bounds in the full product, before quotienting. -/
theorem section_bound {ι : Type u} (ha : ∀ i, (a i).IsRegular) (h : ∀ i, #ι < a i)
    (d : ι → Section a) : ∃ b : Section a, ∀ j i, d j i < b i := by
  choose b hb using fun i => strict_bound (ha i) (h i) (fun j => d j i)
  exact ⟨b, fun j i => hb i j⟩

theorem Possible.lower (h : Possible a κ) (ha : ∀ i, (a i).IsRegular) :
    ∃ i, a i ≤ κ := by
  obtain ⟨_, J, hu, ⟨s⟩, _⟩ := h
  by_contra! hn
  have hl : ∀ i, #(Point κ) < a i := fun i => by simpa only [Point, mk_ord_toType] using hn i
  let d : Point κ → Section a := s.seq
  obtain ⟨b,hb⟩ := section_bound ha hl d
  obtain ⟨j,hj⟩ := s.cofinal b
  exact hu.isProper.not_eventually_of_forall_not
    (P := fun i => b i ≤ d j i) (fun i => (hb j i).not_ge) hj

theorem Possible.upper (h : Possible a κ) : κ ≤ #(Section a) := by
  obtain ⟨_, J, _, ht⟩ := h
  have hu := ht.cardinal_le_of_cofinalFamily (fun x : Section a => x)
    (fun g => ⟨g, (frame a J).eventuallyLe_refl g⟩)
  simpa only [length, Point, mk_ord_toType] using hu

/-- Even on an infinite small index set, every ultrafilter gives the
same true cofinality for the constant regular product. -/
theorem constant_tcf (hκ : κ.IsRegular) (hi : #I < κ) {J : Ideal I} (hj : J.IsProper) :
    HasTrueCofinality (frame (fun _ => κ) J) (length κ) := by
  apply tcf_of_scale _ hκ
  refine ⟨fun x _ => x, ?_, ?_⟩
  · change ∀ {x y : Point κ}, x < y →
      (frame (fun _ => κ) J).eventuallyLt (fun _ => x) (fun _ => y)
    intro x y h
    exact ⟨J.eventually_of_forall (P := fun _ => x ≤ y) (fun _ => h.le),
      hj.not_eventually_of_forall_not (P := fun _ => y ≤ x) (fun _ => h.not_ge)⟩
  · intro g
    let d : I → Point κ := g
    obtain ⟨b,hb⟩ := strict_bound hκ hi d
    exact ⟨b, J.eventually_of_forall (P := fun i => d i ≤ b) (fun i => (hb i).le)⟩

theorem constant_possible_iff [Nonempty I] (hκ : κ.IsRegular) (hi : #I < κ)
    (μ : Cardinal.{u}) : Possible (fun _ : I => κ) μ ↔ μ = κ := by
  constructor
  · rintro ⟨_, J, hu, ht⟩
    exact unique_tcf _ ht (constant_tcf hκ hi hu.1)
  · rintro rfl
    exact possible_coordinate _ (fun _ => hκ) (Classical.arbitrary I)

end InfinitaryCombinatorics.PCF
