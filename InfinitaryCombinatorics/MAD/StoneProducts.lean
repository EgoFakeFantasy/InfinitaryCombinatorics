import InfinitaryCombinatorics.MAD.CompactSeparating
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Hom.BoundedLattice

/-!
# Stone spaces of covering families of Boolean subalgebras

Use two-valued bounded lattice homomorphisms with the topology of
pointwise convergence. Restriction along a subalgebra inclusion is
continuous. A cover of the algebra makes these restrictions jointly
injective, even without a linear ordering of the subalgebras.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal TopologicalSpace

/-- Boolean characters as a subset of the product of discrete two-point spaces. -/
def stoneCharacters (B : Type) [BooleanAlgebra B] : Set (B → Bool) :=
  range fun p : BoundedLatticeHom B Bool => fun b => p b

/-- The pointwise topology on Boolean characters. -/
abbrev BooleanStone (B : Type) [BooleanAlgebra B] := ↥(stoneCharacters B)

theorem isClosed_stoneCharacters (B : Type) [BooleanAlgebra B] :
    IsClosed (stoneCharacters B) := by
  let T := {x : B → Bool | x ⊤ = ⊤}
  let D := {x : B → Bool | x ⊥ = ⊥}
  let R (a b : B) := {x : B → Bool | x (a ⊓ b) = x a ⊓ x b} ∩
    {x : B → Bool | x (a ⊔ b) = x a ⊔ x b}
  have eq : stoneCharacters B = (T ∩ D) ∩ ⋂ a, ⋂ b, R a b := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.map_top',p.map_bot'⟩,mem_iInter₂.mpr fun a b =>
        ⟨p.map_inf' a b,p.map_sup' a b⟩⟩
    rintro ⟨⟨ht,hb⟩,ops⟩
    let p : BoundedLatticeHom B Bool :=
      { toFun := x
        map_bot' := hb
        map_top' := ht
        map_inf' := fun a b => (mem_iInter₂.mp ops a b).1
        map_sup' := fun a b => (mem_iInter₂.mp ops a b).2 }
    exact ⟨p,rfl⟩
  have ev (b : B) : Continuous (fun x : B → Bool => x b) := continuous_apply b
  have bin (op : Bool × Bool → Bool) (a b : B) :
      Continuous (fun x : B → Bool => op (x a,x b)) :=
    (continuous_of_discreteTopology (f := op)).comp ((ev a).prodMk (ev b))
  have ht : IsClosed T := isClosed_eq (ev ⊤) continuous_const
  have hb : IsClosed D := isClosed_eq (ev ⊥) continuous_const
  rw [eq]
  refine (ht.inter hb).inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
  exact (isClosed_eq (ev (a ⊓ b)) (bin (fun z => z.1 ⊓ z.2) a b)).inter
    (isClosed_eq (ev (a ⊔ b)) (bin (fun z => z.1 ⊔ z.2) a b))

instance booleanStoneCompact (B : Type) [BooleanAlgebra B] : CompactSpace (BooleanStone B) :=
  isCompact_iff_compactSpace.mp (isClosed_stoneCharacters B).isCompact

namespace BooleanStone
variable {B D : Type} [BooleanAlgebra B] [BooleanAlgebra D]

/-- Pull a point back along a Boolean homomorphism. -/
def pull (g : BoundedLatticeHom D B) (x : BooleanStone B) : BooleanStone D :=
  ⟨fun a => x.val (g a),by
    obtain ⟨p,eq⟩ := x.property
    exact ⟨p.comp g,funext fun a => congrFun eq (g a)⟩⟩

theorem continuous_pull (g : BoundedLatticeHom D B) : Continuous (pull g) := by
  unfold pull
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact (continuous_apply (g a)).comp continuous_subtypeVal

/-- Restriction to a subalgebra keeps exactly the indicated coordinates. -/
def restrict (A : BooleanSubalgebra B) : BooleanStone B → BooleanStone A := pull A.subtype

@[simp] theorem restrict_apply (A : BooleanSubalgebra B) (x : BooleanStone B) (a : A) :
    (restrict A x).val a = x.val a.val := rfl

theorem continuous_restrict (A : BooleanSubalgebra B) : Continuous (restrict A) :=
  continuous_pull A.subtype

theorem separate_of_cover {ι : Type} (A : ι → BooleanSubalgebra B)
    (cover : ∀ b : B, ∃ i, b ∈ A i) (x y : BooleanStone B)
    (agree : ∀ i, restrict (A i) x = restrict (A i) y) : x = y := by
  apply Subtype.ext
  funext b
  obtain ⟨i,hi⟩ := cover b
  exact congrArg (fun z : BooleanStone (A i) => z.val ⟨b,hi⟩) (agree i)

end BooleanStone

variable {B ι : Type} [BooleanAlgebra B]

theorem sigmaK_le_of_boolean_cover (bad : ¬ SeqCompactSpace (BooleanStone B))
    (A : ι → BooleanSubalgebra B) (cover : ∀ b : B, ∃ i, b ∈ A i)
    (first : ∀ i, FirstCountableTopology (BooleanStone (A i))) :
    sigmaK ≤ #ι := by
  let : ∀ i, FirstCountableTopology (BooleanStone (A i)) := first
  exact sigmaK_le_of_separating_maps bad (fun i => BooleanStone (A i))
    (fun i => BooleanStone.restrict (A i)) (fun i => BooleanStone.continuous_restrict (A i))
    (BooleanStone.separate_of_cover A cover)

/-- In particular this applies to an increasing chain of length ω₁. -/
theorem sigma_eq_aleph_one_of_boolean_cover (bad : ¬ SeqCompactSpace (BooleanStone B))
    (A : ι → BooleanSubalgebra B) (cover : ∀ b : B, ∃ i, b ∈ A i)
    (first : ∀ i, FirstCountableTopology (BooleanStone (A i))) (size : #ι ≤ ℵ₁) :
    sigma = ℵ₁ ∧ sigmaK = ℵ₁ :=
  sigma_eq_aleph_one_of_sigmaK_le ((sigmaK_le_of_boolean_cover bad A cover first).trans size)

end InfinitaryCombinatorics.MADTheory
