import InfinitaryCombinatorics.Forcing.Boolean.CellLower
import InfinitaryCombinatorics.Forcing.Boolean.Ultra

/-! A maximal independent family of names gives a maximal independent
family in the Boolean universe. The small-family obstruction here uses
the reaping number, so the joint application requires 𝔯 = 𝔦. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Independent
open scoped Classical

def listed (F : Set (ℕ → B)) (i : F) := real i.val

theorem combo_eq (p q : Finset (ℕ → B)) :
    cellBits real p q = combo p q := by
  ext n
  simp [cellBits,combo,bits_real,iInf_subtype]

namespace Point
variable (U : Point B) {F : Set (ℕ → B)}

theorem image_part (p : Finset F) :
    U.proj (part (listed F) p) = U.proj (part real (p.image Subtype.val)) := by
  apply U.extensional.eq_of_same_members
  intro x
  rw [part,part,U.finite_mem,U.finite_mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,Finset.mem_image.mpr ⟨_,i.property,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨⟨i,hi⟩,rfl⟩

theorem combo_large (free : Free F) (p q : Finset (ℕ → B))
    (hp : ↑p ⊆ F) (hq : ↑q ⊆ F) (dis : Disjoint p q) :
    Cell_d U.model (U.proj naturals) (U.proj (part real p)) (U.proj (part real q))
      (U.proj (real (combo p q))) ∧
    Large_d U.model (U.proj naturals) (U.proj (real (combo p q))) := by
  refine ⟨by rw [← combo_eq]; exact U.cell_spec real p q,?_⟩
  have inf := free _ ⟨p,q,hp,hq,dis,rfl⟩
  apply (large_reads _ U).mp
  rw [bits_real,infiniteValue_iff.mpr inf]
  exact U.top

theorem free_family (free : Free F) :
    Free_d U.pairs (U.proj naturals) (U.proj (family (listed F))) := by
  have all := U.all_parts (listed F)
    (p := fun x y => value ((args x y).push naturals) (goodCell_m (.bound 0) (.bound 1) (.bound 2)))
    (R := fun V => GoodCell_d V.model (V.proj naturals)) (by
      intro x y V
      rw [← V.truth,goodCell_sat_l]
      rfl) (by
      intro V p q
      rw [V.image_part,V.image_part]
      intro sep
      have sub (s : Finset F) : ↑(s.image Subtype.val) ⊆ F := by
        intro x hx
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
        exact a.property
      refine ⟨_,V.combo_large free _ _ (sub p) (sub q) (Finset.disjoint_left.mpr ?_)⟩
      intro x hx hy
      exact sep (V.proj (real x))
        (V.in_family (fun i : p.image Subtype.val => real i.val) ⟨x,hx⟩)
        (V.in_family (fun i : q.image Subtype.val => real i.val) ⟨x,hy⟩))
  constructor
  · apply (Reads.allOf (listed F) (p := fun a => contained a naturals)
      (R := fun V x => V.model.MemberSubset x (V.proj naturals))
      (fun a => contained_reads a _) U).mp
    exact U.mono U.top (le_iInf fun i => le_of_points fun V _ =>
      (contained_reads _ _ V).mpr (V.real_subset _))
  · intro p q hp hq
    exact all p (U.part_mem (listed F) (fun _ h => h) hp) q (U.part_mem (listed F) (fun _ h => h) hq)

theorem max_family (maximal : MaxIndependent F) :
    MaxFree_d U.pairs (U.proj naturals) (U.proj (family (listed F))) := by
  refine ⟨U.free_family maximal.1,?_⟩
  intro a _ split
  obtain ⟨s,rfl⟩ := U.onto a
  let X := family (listed F)
  let event := value ((args X s).push naturals) (splitCells_m (.bound 0) (.bound 1) (.bound 2))
  have read : Reads event (fun V =>
      SplitCells_d V.pairs (V.proj naturals) (V.proj X) (V.proj s)) := by
    intro V
    unfold event
    rw [← V.truth,splitCells_sat_l V.pairs V.extensional]
    rfl
  apply U.bot
  apply U.mono ((read U).mpr split)
  rw [← maximal.2 (bits s)]
  refine le_iInf fun x => le_iInf fun hx => le_of_points fun V hv => ?_
  obtain ⟨p,q,hp,hq,dis,rfl⟩ := hx
  obtain ⟨spec,large⟩ := V.combo_large maximal.1 p q hp hq dis
  have finite (t : Finset (ℕ → B)) (sub : ↑t ⊆ F) :
      FinitePart_d V.pairs (V.proj naturals) (V.proj X) (V.proj (part real t)) := by
    refine ⟨?_,_,V.num_mem t.card,V.finite_size real t le_rfl⟩
    intro y hy
    obtain ⟨j,rfl⟩ := (V.finite_mem _ _).mp hy
    exact V.in_family (listed F) ⟨j.val,sub j.property⟩
  have sep : Separate_d V.model (V.proj (part real p)) (V.proj (part real q)) := by
    intro y hy hz
    obtain ⟨n,hn,_,hit⟩ := large _ (V.num_mem 0)
    obtain ⟨pos,neg⟩ := (spec.2 n hn).mp hit
    exact neg y hz (pos y hy)
  have cuts := (read V).mp hv _ _ (finite p hp) (finite q hq) sep _ spec
  have pos := (cuts_reads _ _ V).mpr cuts
  rwa [bits_real] at pos

theorem indep_at {κ : Cardinal} (big : ℵ₀ < κ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (ind : IndependenceValue B κ) :
    IndepAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have low : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowIndep_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun a => value (args naturals a) (belowIndep_m (.bound 0) (.bound 1)))
      (R := fun V => BelowIndep_d V.pairs (V.proj naturals))
    · intro a V
      rw [← V.truth,belowIndep_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g sz => V.below_indep big r g sz
  obtain ⟨A,size,hA⟩ := ind.1
  have up := U.family_le (listed A) size
  exact ⟨U.initial_of_minimal up (fun μ hm le => low μ hm _ le (U.max_family hA)),
    ⟨_,up,U.max_family hA⟩,low⟩

end Point
end InfinitaryCombinatorics.Forcing.Boolean
