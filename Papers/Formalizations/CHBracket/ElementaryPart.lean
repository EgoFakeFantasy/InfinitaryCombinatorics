import Formalizations.CHBracket.MembershipIso

/-!
# Transitive collapse of a possibly nontransitive elementary submodel

Extensionality refers to membership inside the submodel. The recursion
uses the well-foundedness of actual membership and only counts
predecessors belonging to the submodel.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

structure Part (V : World) where
  X : Z
  inh : Nonempty ↥X
  subset : X ⊆ V.U
  theory : (structureOn X inh).Models Minus
  transfer : ∀ {n : ℕ} (φ : Formula 1 n) (ρ : Env (structureOn X inh) n),
    Formula.satisfies ρ φ ↔ Formula.satisfies (ℳ := V.M)
      ⟨fun i => ⟨(ρ.bound i).val,subset (ρ.bound i).property⟩,
       fun i => ⟨(ρ.free i).val,subset (ρ.free i).property⟩⟩ φ

namespace Part
variable {V : World} (M : Part V)

abbrev model := structureOn M.X M.inh

def contents (a : Z) (f : ∀ b, b ∈ a → Z) : Z :=
  ZFSet.range (fun b : {b : ↥a // b.val ∈ M.X} => f b.val.val b.val.property)

def col : Z → Z := ZFSet.mem_wf.fix (C := fun _ => Z) M.contents

theorem predecessor (a z : Z) : z ∈ M.col a ↔ ∃ b ∈ M.X, b ∈ a ∧ M.col b = z := by
  have eq : M.col a = M.contents a (fun b _ => M.col b) :=
    ZFSet.mem_wf.fix_eq (C := fun _ => Z) M.contents a
  rw [eq,contents,ZFSet.mem_range]
  exact ⟨fun ⟨b,e⟩ => ⟨_,b.property,b.val.property,e⟩,
    fun ⟨b,h,t,e⟩ => ⟨⟨⟨b,t⟩,h⟩,e⟩⟩

theorem member {a b : Z} (ha : a ∈ M.X) (h : a ∈ b) : M.col a ∈ M.col b :=
  (M.predecessor _ _).mpr ⟨_,ha,h,rfl⟩

theorem unique (z : Z) : ∀ a ∈ M.X, ∀ b ∈ M.X, M.col a = z → M.col b = z → a = b := by
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    intro a ha b hb l r
    refine congrArg (fun t : ↥M.X => t.val)
      (M.theory.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ ?_)
    intro t
    change t.val ∈ a ↔ t.val ∈ b
    have step (x y : Z) (e : M.col x = z) (f : M.col y = z) (m : t.val ∈ x) :
        t.val ∈ y := by
      have p : M.col t.val ∈ z := e ▸ M.member t.property m
      obtain ⟨w,u,v,g⟩ := (M.predecessor y _).mp (f.symm ▸ p)
      exact ih _ p _ u _ t.property g rfl ▸ v
    exact ⟨step _ _ l r,step _ _ r l⟩

theorem injective {a b : Z} (ha : a ∈ M.X) (hb : b ∈ M.X) (e : M.col a = M.col b) : a = b :=
  M.unique _ _ ha _ hb e rfl

theorem member_iff {a b : Z} (ha : a ∈ M.X) : M.col a ∈ M.col b ↔ a ∈ b := by
  refine ⟨fun h => ?_,M.member ha⟩
  obtain ⟨y,m,l,e⟩ := (M.predecessor _ _).mp h
  exact M.injective m ha e ▸ l

def image : Z := ZFSet.range fun x : ↥M.X => M.col x.val

theorem hit {a} (h : a ∈ M.X) : M.col a ∈ M.image := ZFSet.mem_range.mpr ⟨⟨a,h⟩,rfl⟩

theorem transitive : M.image.IsTransitive := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨_,m,_,rfl⟩ := (M.predecessor _ _).mp hy
  exact M.hit m

def out (a : ↥M.X) : ↥M.image := ⟨_,M.hit a.property⟩

def bijection : ↥M.X ≃ ↥M.image := Equiv.ofBijective M.out (by
  constructor
  · intro a b e
    exact Subtype.ext (M.injective a.property b.property (congrArg Subtype.val e))
  intro x
  obtain ⟨a,e⟩ := ZFSet.mem_range.mp x.property
  exact ⟨a,Subtype.ext e⟩)

end Part

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
