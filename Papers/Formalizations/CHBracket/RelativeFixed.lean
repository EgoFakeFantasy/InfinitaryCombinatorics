import Formalizations.CHBracket.RelativeNormal
import Formalizations.CHBracket.RelativeFactor

/-!
# Fixed initial segments of internally coded maps

Internal foundation applies because failure to be fixed can be read
from a graph in the ambient model.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

theorem CodedMap.fixed {A B : S.Domain} {e : {x // S.mem x A} → {x // S.mem x B}}
    {G} (c : CodedMap (S := S) e G) (Z : S.Models ZF)
    {d} (t : S.TransitiveSet d) (s : S.MemberSubset d A)
    (h : ∀ x (m : S.mem x d) y, S.mem y (e ⟨x,s x m⟩).val ↔
      ∃ a, ∃ b : S.mem a d, S.mem a x ∧ (e ⟨a,s a b⟩).val = y) :
    ∀ x (m : S.mem x d), (e ⟨x,s x m⟩).val = x := by
  have K := ZF.modelsKP Z
  obtainₛ D, r := ⟪x ∈ d | ¬ Rd_entry_d(x,x,G)⟫
  intro x m
  by_contra p
  have a : S.mem x D := (r _).mpr ⟨m,fun q => p (c.read K _ q)⟩
  obtain ⟨y,n,k⟩ := KP.mem_minimal_exists_d K ⟨_,a⟩
  obtain ⟨b,u⟩ := (r _).mp n
  have ih (z) (a : S.mem z y) : (e ⟨z,s _ (t y b z a)⟩).val = z := by
    apply c.read K
    by_contra no
    exact k z ((r z).mpr ⟨t y b _ a,no⟩) a
  have eq : (e ⟨y,s _ b⟩).val = y := by
    apply Z.1.eq_of_same_members
    intro z
    rw [h y b z]
    constructor
    · rintro ⟨z',_,a,rfl⟩
      rw [ih z' a]
      exact a
    exact fun a => ⟨z,t y b z a,a,ih z a⟩
  have f := c.2 ⟨y,s y b⟩
  rw [eq] at f
  exact u f

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

theorem identity_exists : ∃ f : P.Rep, ∀ i, S.mem i P.I → (P.val f i).val = i := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K P.carrier P.carrier
  obtainₛ R, r := ⟪p ∈ D | ∃ x y, kpair0_sat_l(p,x,y) ∧ x = y⟫ via sep
  have t : Table P.carrier P.carrier R Eq := cut_table K d r
  obtain ⟨f,u⟩ := P.choose_values t (fun _ m => ⟨_,m,rfl⟩)
  exact ⟨f,fun _ m => congrArg Subtype.val (u ⟨_,W.down P.i_mem m⟩ m).symm⟩

def identity := P.identity_exists.choose
theorem id_val {i} (m : S.mem i P.I) : (P.val P.identity i).val = i :=
  P.identity_exists.choose_spec i m

end Index

namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)

theorem j_mem (x y : W.X.Domain) :
    S.mem (V.j x).val (V.j y).val ↔ S.mem x.val y.val := by
  rw [j,j,tag,tag]
  change S.mem (V.value _) (V.value _) ↔ _
  rw [V.mem_iff]
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := P.point h
    rw [P.fixed_val _ m,P.fixed_val _ m] at e
    exact e
  exact fun k => P.all fun i m => by rw [P.fixed_val _ m,P.fixed_val _ m]; exact k

theorem j_trans {a : W.X.Domain} (h : S.TransitiveSet a.val) :
    S.TransitiveSet (V.j a).val := by
  intro x m y t
  obtain ⟨f,rfl⟩ := V.covers (V.tr _ (V.j a).property _ m)
  obtain ⟨g,rfl⟩ := V.covers (V.tr _ (V.hit f) _ t)
  apply (V.mem_iff g (P.fixed a)).mpr
  refine P.mono (P.both.mpr ⟨(V.mem_iff f (P.fixed a)).mp m,(V.mem_iff _ _).mp t⟩) ?_
  intro i n p
  rw [P.fixed_val _ n] at p ⊢
  exact h _ p.1 _ p.2

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
