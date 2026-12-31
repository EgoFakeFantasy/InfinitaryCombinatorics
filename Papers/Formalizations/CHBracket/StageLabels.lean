import Formalizations.CHBracket.GradeRebase

/-!
# A table of root decisions for a sequence of tail conditions

A row of the table records that some earlier condition selects the given
value. Labels are read below that witness and below the root of the value.
The resulting relation is closed under strengthening the root.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ v₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

set_predicate Over_d / stageOver_m (k B R L α p a q) in S :=
  ⟪rebaseRows_sat_l(k,B,R,L,α,p,q) ∧ restrict_sat_l(k,B,R,L,α,q,a)⟫

set_predicate Label_d / stageLabel_m (k B R L α F n p a) in S :=
  ⟪level_sat_l(k,B,L,α,a) ∧ p ∈ B ∧
    (∃ b ∈ B, restrict_sat_l(k,B,R,L,α,p,b) ∧ rd_entry0_sat_l(a,b,R)) ∧
    ∃ z, kpair0_sat_l(z,n,p) ∧ ∃ c ∈ B, level_sat_l(k,B,L,α,c) ∧
      rd_entry0_sat_l(z,c,F) ∧ rd_entry0_sat_l(a,c,R)⟫

set_predicate Subroot_d / stageSubroot_m (k B R L α a b) in S :=
  ⟪level_sat_l(k,B,L,α,b) ∧ rd_entry0_sat_l(b,a,R)⟫

variable (π : Filtration S)

abbrev Over (α p a q) := Over_d (S := S) π.k π.B π.R π.L α p a q
abbrev Label (α F n p a) := Label_d (S := S) π.k π.B π.R π.L α F n p a
abbrev Subroot (α a b) := Subroot_d (S := S) π.k π.B π.R π.L α a b

theorem sub_refl (l : π.Level α a) : Subroot π α a a := ⟨l,π.refl l.1⟩

theorem sub_trans (la : π.Level α a) (e : Subroot π α a b) (d : Subroot π α b c) :
    Subroot π α a c :=
  ⟨d.1,π.trans d.1.1 e.1.1 la.1 d.2 e.2⟩

theorem label_down (t : Label π α F n p a) (h : Subroot π α a b) : Label π α F n p b := by
  obtain ⟨la,hp,⟨r,hr,pr,ar⟩,z,k,x,hx,lx,w',ax⟩ := t
  exact ⟨h.1,hp,⟨r,hr,pr,π.trans h.1.1 la.1 hr h.2 ar⟩,z,k,x,hx,lx,w',
    π.trans h.1.1 la.1 hx h.2 ax⟩

theorem from_label (ak : S.mem α π.k) (l : Label π α F n p a) :
    ∃ q, Over π α p a q := by
  obtain ⟨la,hp,⟨_,_,v,g⟩,_⟩ := l
  exact π.rebase_to (.inr ak) hp v la g

theorem lower_over (ak : S.mem α π.k) (t : Over π α p a q) (e : Subroot π α a b) :
    ∃ r, Over π α q b r ∧ Over π α p b r := by
  obtain ⟨r,x,y⟩ := π.rebase_to (.inr ak) (π.rebase_le t.1).1 t.2 e.1 e.2
  exact ⟨r,⟨x,y⟩,π.rebase_trans t.1 x,y⟩

theorem over_weaker (u : Over π α p a q) (v : Over π α p b r) (ba : π.Le b a) :
    Over π α q b r := by
  obtain ⟨hq,qp⟩ := π.rebase_le u.1
  obtain ⟨hr,rp⟩ := π.rebase_le v.1
  have rq := π.rebase_mono u.1 hr rp v.2 u.2 ba
  have m := π.rebase_meet v.1 v.2
  exact ⟨⟨hq,b,v.2.1.1,v.2,hr,rq,v.2.2.1,fun _ hx xq xb =>
    m.2.2.2 _ hx (π.trans hx hq u.1.1 xq qp) xb⟩,v.2⟩

theorem compare_over (u : Over π α p a q) (v : Over π α r a s) (rp : π.Le r p) :
    π.Le s q :=
  (π.rebase_meet u.1 u.2).2.2.2 _ (π.rebase_le v.1).1
    (π.trans (π.rebase_le v.1).1 v.1.1 u.1.1 (π.rebase_le v.1).2 rp) v.2.2.1

end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
