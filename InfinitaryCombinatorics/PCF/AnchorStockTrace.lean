import InfinitaryCombinatorics.PCF.AnchorStationaryStock

/-!
# High actual contact on every stationary subtrace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- Neither the threshold nor the ambient generator system depends on the
stationary subtrace. The chosen anchor can depend on it. -/
theorem TracePlateau.subtrace (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ha : d ≤ a)
    (ht : T ⊆ anchorStock k μ G E a) (hs : PcfProject.Stationary T) :
    PcfProject.Stationary (clubSites (HighContact k T a) univ) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  have qt := q.restrict hs (show T ⊆ E from fun _ h' => (ht h').1)
  obtain ⟨F,hF,hw⟩ := row_anchor_club hd h.uncountable h.large h.system hs qt.rows
  obtain ⟨p,hp⟩ := stationary_nonempty (stationary_inter_isClub hco hs hF)
  refine stationary_mono ?_ (stationary_inter_isClub hco (ht hp.1).2 hF)
  rintro i ⟨hi,hif⟩
  have z := hi.retarget (hw i hif p hp hi.early)
  obtain ⟨K,hK,hn⟩ := z.cross h
  exact ⟨K,⟨hK,z.countable,z.values h qt ha Subset.rfl hK (hn i z)⟩,
    K.eventually_of_forall fun _ => trivial⟩

end InfinitaryCombinatorics.PCF
