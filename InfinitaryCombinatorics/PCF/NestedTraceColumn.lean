import InfinitaryCombinatorics.PCF.NestedTraceMaximum

/-!
# An actual regular column of prefix readings, chosen before the next outer law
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
structure TraceColumn (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (p : Point δ → Cardinal.{u}) : Prop where
  ultra : ∀ j, (V j).IsUltrafilterDual
  reads : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (p j))
  regular : ∀ j, (p j).IsRegular
  width : ∀ j, #(Point δ) < p j
  active : ∀ j ∈ StrictLimitPoints E, CutLaw E j (V j)

theorem NestedTrace.column (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ V p, TraceColumn k E V p := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨l,_,hl⟩ := w.stationary _ (strictLimitPoints_isClub hco (stationary_isCofinal w.stationary))
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  have hex (j : Point δ) : ∃ U : Ideal (Point δ),
      U.IsUltrafilterDual ∧ (j ∈ StrictLimitPoints E → CutLaw E j U) := by
    by_cases hj : j ∈ StrictLimitPoints E
    · obtain ⟨U,hU⟩ := prefix_cut_exists hj
      exact ⟨U,hU.ultra,fun _ => hU⟩
    exact ⟨W,hW.ultra,fun hj' => (hj hj').elim⟩
  choose V hv ha using hex
  choose p hp ht using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h.aleph (t,0)) (hv j)
  refine ⟨V,p,hv,ht,hp,?_,ha⟩
  intro j
  have hu := terminal_tcf_possible h.aleph h.size (hv j) (ht j)
  obtain ⟨⟨t,n⟩,hl⟩ := hu.lower (rowArray_regular h.aleph)
  exact ((h.size t).trans (base_lt_horizontalRow k n t)).trans_le hl

end InfinitaryCombinatorics.PCF
