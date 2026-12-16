import InfinitaryCombinatorics.PCF.TerminalExitCertificate

/-!
# Two nested columns with distinct readings at every cut of a common club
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
structure TerminalColumnPair (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E T D : Set (Point δ)) (d b : ℕ)
    (p q : Point δ → Cardinal.{u}) : Prop where
  left : NestedTrace k μ G E d
  right : NestedTrace k μ G T b
  left_read : ∃ V, TraceColumn k E V p
  right_read : ∃ V, TraceColumn k T V q
  club : IsClub D
  limits : D ⊆ StrictLimitPoints E ∩ StrictLimitPoints T
  apart : ∀ i ∈ D, p i ≠ q i
  forward : T ∩ D ⊆ lateFront k E
  backward : E ∩ D ⊆ lateFront k T

theorem TerminalColumnPair.swap (z : TerminalColumnPair k μ G E T D d b p q) :
    TerminalColumnPair k μ G T E D b d q p :=
  ⟨z.right,z.left,z.right_read,z.left_read,z.club,
    fun _ hi => ⟨(z.limits hi).2,(z.limits hi).1⟩,
    fun _ hi => (z.apart _ hi).symm,z.backward,z.forward⟩

theorem NestedTrace.pair (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ht : T ⊆ lateFront k E) :
    ∃ D p q, TerminalColumnPair k μ G E T D d b p q := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨V,p,z⟩ := w.column h hd
  obtain ⟨W,q,y⟩ := r.column h hd
  obtain ⟨l,hl⟩ := z.separated w h y r hd ht
  obtain ⟨F,hF,hf⟩ := y.off_front r h hd
  have ha := strictLimitPoints_isClub hco (stationary_isCofinal w.stationary)
  have hb := strictLimitPoints_isClub hco (stationary_isCofinal r.stationary)
  have hD := (ha.inter hco hb).inter hco ((isClub_Ici l).inter hco hF)
  refine ⟨_,p,q,w,r,⟨V,z⟩,⟨W,y⟩,hD,inter_subset_left,
    fun _ hi => hl _ hi.2.1 hi.1.1 hi.1.2,fun _ hi => ht hi.1,?_⟩
  intro i hi
  apply hf _ hi.2.2.2 (w.countable _ hi.1)
  exact fun e => hl i hi.2.2.1 hi.2.1.1 hi.2.1.2
    ((z.own w h hi.1 hi.2.1.1).trans e.symm)

end InfinitaryCombinatorics.PCF
