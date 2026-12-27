import Formalizations.CHBracket.EmbeddingSource

/-!
# The action on sets and sequences

Evaluate an internally coded elementary map on the induced membership
structures. The target inherits separation from the source.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Embeddings
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B a b c d e g h i j k m n p q r s t x y z : S.Domain}

theorem output (tr : S.TransitiveSet U) (h : S.mem r U) (l : Link_d S r i x) :
    S.mem x U := by
  obtain ⟨v,t,a,b,_,g,k₀⟩ := l
  have y := tr _ (tr _ h _ t) b ((k₀ _).mpr (.inr rfl))
  exact tr _ y _ ((g x).mpr (.inr rfl))

theorem separation (m : S.Models ZFCMinus) : Sep_schema_d S := by
  intro n φ ρ A
  have s := m.2 _ (.separation φ) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp
      s ρ.bound) A

namespace Arrow
variable (W : Arrow (S := S) κ)
abbrev tr := W.src.1.1.1
abbrev base := W.src.2.2.2.1
abbrev X := part S W.U ⟨κ,W.base⟩
abbrev Y := part S W.V ⟨κ,W.dest⟩
abbrev K : W.X.Domain := ⟨_,W.base⟩
abbrev seed : W.Y.Domain := ⟨_,W.dest⟩
abbrev theory : W.X.Models ZFCMinus := minus_of_model W.zfc.1 W.src.1 ⟨_,W.base⟩
abbrev kp := ZFCMinus.models_kp_l W.theory
abbrev outer := ZF.modelsKP (ZFC.models_zf_l W.zfc)
abbrev small (h : S.mem i κ) : W.X.Domain := ⟨i,W.tr _ W.base _ h⟩

theorem target : W.Y.Models ZFCMinus := by
  constructor
  · constructor
    exact fun x y h => Subtype.ext (W.zfc.1.eq_of_same_members _ _ ((same W.trg x y).mpr h))
  intro t m ν
  exact (W.elem t.formula t.freeClosed ⟨Fin.elim0,fun _ => W.K⟩ ⟨Fin.elim0,ν⟩
    (fun i => Fin.elim0 i)).mp (W.theory.2 _ m (fun _ => W.K))

theorem fixed (h : S.mem i κ) : (W.j (W.small h)).val = i :=
  W.coded.read W.outer _ (W.fixes _ h)

theorem critical : W.Y.mem W.seed (W.j W.K) := by
  obtain ⟨b,f,t⟩ := W.moves
  change S.mem κ (W.j W.K).val
  rwa [W.coded.read W.outer W.K f]

theorem mem (x y : W.X.Domain) :
    W.X.mem x y ↔ W.Y.mem (W.j x) (W.j y) :=
  W.elem (n := 2) (.mem (.bound 0) (.bound 1)) ⟨rfl,rfl⟩
    ⟨![x,y],fun _ => x⟩ ⟨![W.j x,W.j y],fun _ => W.j x⟩ (by intro i; fin_cases i <;> rfl)

theorem entry (r x y : W.X.Domain) : Link_d W.X r x y ↔ Link_d S r.val x.val y.val := by
  let ρ : Env W.X 3 := ⟨![x,y,r],fun _ => r⟩
  let f : W.X.Domain → S.Domain := Subtype.val
  have full (a : W.X.Domain) (b : S.Domain) :
      S.mem b (f a) ↔ ∃ z, W.X.mem z a ∧ f z = b :=
    ⟨fun m => ⟨⟨_,W.tr _ a.property _ m⟩,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩
  rw [link,link]
  exact (rd_entry0_sat_l W.theory.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l f (fun _ _ h => Subtype.ext h) full (rd_entry0_delta_l _ _ _) ρ).trans
      (rd_entry0_sat_l W.zfc.1 _ _ _ _))

theorem map_entry (r x y : W.X.Domain) (t : Link_d W.X r x y) :
    Link_d W.Y (W.j r) (W.j x) (W.j y) := by
  let ρ : Env W.X 3 := ⟨![r,x,y],fun _ => r⟩
  let η : Env W.Y 3 := ⟨![W.j r,W.j x,W.j y],fun _ => W.j r⟩
  have a := W.elem (link_m (.bound 0) (.bound 1) (.bound 2)) (by closedₛ) ρ η
    (by intro i; fin_cases i <;> rfl)
  exact (link_sat_l W.Y W.target.1 η _ _ _).mp (a.mp ((link_sat_l W.X W.theory.1 ρ _ _ _).mpr t))

end Arrow

end Embeddings
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
