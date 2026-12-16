import InfinitaryCombinatorics.PCF.ColumnUniformCutoff

/-!
# Thin the source once and keep all late heights and the entire target trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TerminalColumnPair.uniform (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S) (N : ℕ) :
    ∃ A ⊆ S, PcfProject.Stationary A ∧ ∃ a ≥ N, MissesColumn k G A T a := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨l,hl⟩ := z.omitted_tail h hd
  obtain ⟨t,ht⟩ := exists_gt l
  have hR := stationary_inter_isClub hco hS (isClub_Ici t)
  have ho (j) (hj : j ∈ S ∩ Ici t) := hl _ (hs hj.1) (ht.trans_le hj.2)
  obtain ⟨n,A,hA,ha,h'⟩ := station_constant_nat hd h.uncountable hR
    (fun j n => ∀ m ≥ n, ∀ i ∈ T, (j,m+1) ∉ G (horizontalRow k 0 i))
    (fun j hj => z.right.uniform_avoid h hd (ho j hj))
  refine ⟨A,hA.trans inter_subset_left,ha,max n N,le_max_right _ _,?_⟩
  rintro i hi ⟨j,_|m⟩ ⟨hj,hm⟩
  · exact ho j (hA hj) i hi
  exact h' j hj m ((le_max_left _ _).trans (Nat.le_of_lt_succ
    (hm.resolve_left (Nat.succ_ne_zero _)))) i hi

theorem MissesColumn.spectral (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hi : i ∈ T) (ht : OnSupport (rowArray k) (columnMenu S a) τ)
    {x : Point δ × ℕ} (hx : x ∈ G (horizontalRow k 0 i)) : rowArray k x ≠ τ := by
  rintro rfl
  obtain ⟨U,hu,hs,ht'⟩ := ht
  have hp := rowArray_progressive h.aleph h.size
  have he := ((h.system.readout_iff (rowArray_regular h.aleph) hp hp hu.1 id).mp ht').1
  apply hs
  apply U.subset_small he
  intro y hy hy'
  exact v _ hi _ hy (h.system.transitive _ _ hx hy')

end InfinitaryCombinatorics.PCF
