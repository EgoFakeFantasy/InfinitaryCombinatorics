import InfinitaryCombinatorics.Forcing.Completion
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Zorn

/-!
# Finite Boolean extension over a preorder

Each condition carries a proper filter of events. Filters grow under
strengthening. A maximal such table decides every fixed event densely.
It induces a Boolean homomorphism into the regular open completion.
No preservation of arbitrary joins is asserted.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing Heyting
noncomputable section

universe u v
variable {P : Type u} [Preorder P] {B : Type v} [BooleanAlgebra B]

structure FilterTable (D : Set (P × B)) : Prop where
  one (p : P) : (p,⊤) ∈ D
  proper (p : P) : (p,⊥) ∉ D
  down {p q : P} {b : B} : q ≤ p → (p,b) ∈ D → (q,b) ∈ D
  up {p : P} {b c : B} : b ≤ c → (p,b) ∈ D → (p,c) ∈ D
  meet {p : P} {b c : B} : (p,b) ∈ D → (p,c) ∈ D → (p,b ⊓ c) ∈ D

namespace FilterTable
variable {D : Set (P × B)}

theorem extend (h : FilterTable D) :
    ∃ E, D ⊆ E ∧ Maximal FilterTable E := by
  refine zorn_subset_nonempty {E : Set (P × B) | FilterTable E} ?_ D h
  intro c sub chain ne
  obtain ⟨E,hE⟩ := ne
  refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
  refine ⟨fun p => mem_sUnion.mpr ⟨E,hE,(sub hE).one p⟩,?_,?_,?_,?_⟩
  · rintro p ⟨F,hF,hp⟩
    exact (sub hF).proper p hp
  · rintro p q b l ⟨F,hF,hp⟩
    exact mem_sUnion.mpr ⟨F,hF,(sub hF).down l hp⟩
  · rintro p b a l ⟨F,hF,hp⟩
    exact mem_sUnion.mpr ⟨F,hF,(sub hF).up l hp⟩
  · rintro p a b ⟨F,hF,ha⟩ ⟨G,hG,hb⟩
    rcases chain.total hF hG with fg|gf
    · exact mem_sUnion.mpr ⟨G,hG,(sub hG).meet (fg ha) hb⟩
    exact mem_sUnion.mpr ⟨F,hF,(sub hF).meet ha (gf hb)⟩

/-- Add b at all refinements of p. At such a condition the new
filter contains c precisely when the old one contains bᶜ ⊔ c. -/
theorem gap (mx : Maximal FilterTable D) {p : P} {b : B} (out : (p,b) ∉ D) :
    ∃ q ≤ p, (q,bᶜ) ∈ D := by
  have h := mx.prop
  by_contra! bad
  let E : Set (P × B) := {z | (z ∈ D) ∨ (z.1 ≤ p ∧ (z.1,bᶜ ⊔ z.2) ∈ D)}
  have incl : D ⊆ E := fun _ hz => Or.inl hz
  have local_iff {q : P} {c : B} (l : q ≤ p) : (q,c) ∈ E ↔ (q,bᶜ ⊔ c) ∈ D :=
    ⟨fun he => he.elim (fun hd => h.up le_sup_right hd) And.right,fun hd => Or.inr ⟨l,hd⟩⟩
  have good : FilterTable E := by
    refine ⟨fun q => incl (h.one q),?_,?_,?_,?_⟩
    · rintro q (hd|⟨l,hd⟩)
      · exact h.proper q hd
      exact bad q l (by simpa only [sup_bot_eq] using hd)
    · rintro q r c l (hd|⟨le,hd⟩)
      · exact incl (h.down l hd)
      exact Or.inr ⟨l.trans le,h.down l hd⟩
    · rintro q c d l (hd|⟨le,hd⟩)
      · exact incl (h.up l hd)
      exact Or.inr ⟨le,h.up (sup_le_sup_left l _) hd⟩
    · intro q c d hc hd
      by_cases l : q ≤ p
      · rw [local_iff l,sup_inf_left]
        exact h.meet ((local_iff l).mp hc) ((local_iff l).mp hd)
      exact incl (h.meet (hc.resolve_right fun e => l e.1) (hd.resolve_right fun e => l e.1))
  apply out
  rw [mx.eq_of_le good incl,local_iff le_rfl,sup_comm,sup_compl_eq_top]
  exact h.one p

def lower (h : FilterTable D) (b : B) : LowerSet P :=
  ⟨{p | (p,b) ∈ D}, fun _ _ l hp => h.down l hp⟩

def val (h : FilterTable D) (b : B) : Completion P := Regular.toRegular (h.lower b)

theorem cone_val (h : FilterTable D) {p : P} {b : B} (hp : (p,b) ∈ D) :
    cone p ≤ h.val b :=
  Regular.toRegular.monotone (LowerSet.Iic_le.mpr hp : LowerSet.Iic p ≤ h.lower b)

theorem val_inf (h : FilterTable D) (a b : B) :
    h.val (a ⊓ b) = h.val a ⊓ h.val b := by
  have eq : h.lower (a ⊓ b) = h.lower a ⊓ h.lower b := by
    apply LowerSet.ext
    exact Set.ext fun _ => ⟨fun he => ⟨h.up inf_le_left he,h.up inf_le_right he⟩,
      fun he => h.meet he.1 he.2⟩
  apply Regular.coe_injective
  simp only [val, Regular.coe_inf, Regular.coe_toRegular,eq,compl_compl_inf_distrib]

theorem val_bot (h : FilterTable D) : h.val ⊥ = ⊥ := by
  have eq : h.lower ⊥ = ⊥ :=
    LowerSet.ext (Set.ext fun p => ⟨fun he => (h.proper p he).elim,fun he => False.elim he⟩)
  apply Regular.coe_injective
  simp only [val,eq,Regular.coe_toRegular,Regular.coe_bot,compl_bot,compl_top]

theorem val_top (h : FilterTable D) : h.val ⊤ = ⊤ := by
  have eq : h.lower ⊤ = ⊤ :=
    LowerSet.ext (Set.ext fun p => ⟨fun _ => trivial,fun _ => h.one p⟩)
  apply Regular.coe_injective
  simp only [val,eq,Regular.coe_toRegular,Regular.coe_top,compl_bot,compl_top]

theorem val_compl (mx : Maximal FilterTable D) (b : B) :
    mx.prop.val bᶜ = (mx.prop.val b)ᶜ := by
  have h := mx.prop
  apply IsCompl.eq_compl
  constructor
  · rw [disjoint_iff,← h.val_inf,inf_comm,inf_compl_eq_bot,h.val_bot]
  · apply codisjoint_iff.mpr
    have test (p : P) : ∃ q ≤ p, cone q ≤ h.val bᶜ ⊔ h.val b := by
      by_cases he : (p,b) ∈ D
      · exact ⟨p,le_rfl,(h.cone_val he).trans le_sup_right⟩
      obtain ⟨q,l,hq⟩ := gap mx he
      exact ⟨q,l,(h.cone_val hq).trans le_sup_left⟩
    by_contra ne
    have nz : (h.val bᶜ ⊔ h.val b)ᶜ ≠ ⊥ := by
      intro hz
      apply ne
      rw [← compl_compl (h.val bᶜ ⊔ h.val b),hz,compl_bot]
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ nz
    obtain ⟨q,l,hq⟩ := test p
    exact cone_pos q (bot_unique ((le_inf hq ((cone_mono l).trans hp)).trans
      (inf_compl_eq_bot).le))

def hom (mx : Maximal FilterTable D) : BoundedLatticeHom B (Completion P) where
  toFun := mx.prop.val
  map_inf' := mx.prop.val_inf
  map_top' := mx.prop.val_top
  map_bot' := mx.prop.val_bot
  map_sup' a b := by
    rw [← compl_compl (a ⊔ b),compl_sup,val_compl mx,mx.prop.val_inf,
      val_compl mx,val_compl mx,compl_inf,compl_compl,compl_compl]

theorem extension (h : FilterTable D) :
    ∃ f : BoundedLatticeHom B (Completion P), ∀ p b, (p,b) ∈ D → cone p ≤ f b := by
  obtain ⟨E,le,mx⟩ := h.extend
  exact ⟨hom mx,fun _ _ he => mx.prop.cone_val (le he)⟩

end FilterTable
end
end InfinitaryCombinatorics.Formalizations.CHBracket
