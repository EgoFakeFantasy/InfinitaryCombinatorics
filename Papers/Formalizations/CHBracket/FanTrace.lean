import Formalizations.CHBracket.FanHeights
import Formalizations.CHBracket.FanImages

/-!
# Capturing the codes of the actual levels by one ground slalom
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

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}
variable {N : Structure.{1}}
namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

theorem codes (r : Catalogue I w B T K c L) (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (fn : S.IsSetFunctionFromTo I g w w) :
    ∃ f', N.IsSetFunctionFromTo J f' (δ.e w) (δ.e w) ∧
      ∀ n i, Rd_entry_d n i f' → Code_d J p' (δ.e g) (δ.e c) n i := by
  let ρ := (((Definable.nilEnv p').push p').push (δ.e g)).push (δ.e c)
  let φ : BinarySchema 3 := { code := closedₛ code_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n i : φ.denote ρ n i ↔ Code_d J p' (δ.e g) (δ.e c) n i :=
    readₛ code_sat_l J δ.target.1 ((ρ.push n).push i) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  obtain ⟨y,t,u⟩ := ZFC.uniformize_formula_l J δ.target φ ρ (X := δ.e w) (Y := δ.e w) (by
    intro n hn
    obtain ⟨x,b,rfl⟩ := (δ.all _ _).mp hn
    obtain ⟨m,d,a⟩ := fn.2.2 _ b
    obtain ⟨E,e⟩ := layer δ.target p' (δ.e m)
    obtain ⟨A,k,rfl⟩ := (δ.all K E).mp (δ.level_code r v (δ.mem.mpr d) e)
    obtain ⟨i,j,l⟩ := r.number.1.2.2 _ k
    exact ⟨δ.e i,δ.mem.mpr j,(read _ _).mpr ⟨δ.e m,δ.e A,δ.entry.mp a,e,δ.entry.mp l⟩⟩)
  exact ⟨y,t,fun n i e => (read _ _).mp (u n i e)⟩

theorem trace_levels (r : Catalogue I w B T K c L) (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (fn : S.IsSetFunctionFromTo I g w w) (width : Narrow.Budget_d I w h) :
    ∃ a s, Narrow.Positive_d I w a ∧ Narrow.Fits_d I w a h s ∧
      ∀ n m, Rd_entry_d n m g → ∃ E i, S.mem E K ∧ Rd_entry_d E i c ∧ Rd_entry_d n i s ∧
        Layer_d J p' (δ.e m) (δ.e E) := by
  obtain ⟨f',f,l⟩ := δ.codes r v fn
  obtain ⟨Y,b⟩ := Narrow.reservoir δ.source w h
  obtain ⟨u,t,m⟩ := δ.trace Y ⟨h,width,b⟩ f' f
  obtain ⟨s,k,rfl⟩ := (δ.all _ _).mp t
  obtain ⟨a,p,q⟩ := (b _).mp k
  refine ⟨a,s,p,q,fun n x y => ?_⟩
  obtain ⟨i,d,b'⟩ := f.2.2 _ (δ.mem.mpr (fn.input_mem_of_pairMember y))
  obtain ⟨x',E',v',w',l'⟩ := l _ _ b'
  obtain ⟨i₀,_,rfl⟩ := (δ.all _ _).mp d
  have eq := (show N.IsSetFunctionFromTo J (δ.e g) (δ.e w) (δ.e w) from
    image_function_l δ.e δ.inj δ.all fn).1.2 _ _ _ v' (δ.entry.mp y)
  subst x'
  obtain ⟨E,hE,rfl⟩ := (δ.all _ _).mp (δ.level_code r v
    (δ.mem.mpr (fn.output_mem_of_pairMember y)) w')
  obtain ⟨t',r',u'⟩ := b'
  exact ⟨E,i₀,hE,δ.entry.mpr l',δ.entry.mpr ⟨t',r',m _ u'⟩,w'⟩

theorem heights_ground (space' : Fseq_space_d I w B T) (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (width : Narrow.Budget_d I w h) :
    ∃ g, S.IsSetFunctionFromTo I g w w ∧ ∀ n m, Rd_entry_d n m g →
      S.mem n m ∧ ∀ k A D, Rd_entry_d n k h → Layer_d I T n A → Jobs_d I A k B D →
        Full_d J p' (δ.e n) (δ.e m) (δ.e D) := by
  have fn : N.IsSetFunctionFromTo J (δ.e h) (δ.e w) (δ.e w) :=
    image_function_l δ.e δ.inj δ.all width.1.1
  obtain ⟨f,t,u⟩ := heights δ.target δ.nat v fn
  obtain ⟨W,space⟩ := ZF.exists_functionSpace (ZFC.models_zf_l δ.source) I w w
  obtain ⟨y,k,b⟩ := (δ.bound W space).2 f t
  obtain ⟨g,m,rfl⟩ := (δ.all _ _).mp k
  have fg := (space _).mp m
  refine ⟨g,fg,fun n m e => ?_⟩
  obtain ⟨l,_,v'⟩ := t.2.2 _ (δ.mem.mpr (fg.input_mem_of_pairMember e))
  have lm := b _ _ _ v' (δ.entry.mp e)
  have rise := u _ _ v'
  have hm := δ.mem.mpr (fg.output_mem_of_pairMember e)
  have facts k A D (o : Rd_entry_d n k h) (j : Layer_d I T n A) (u' : Jobs_d I A k B D) :=
    sufficient δ.target δ.nat v fn rise (δ.entry.mp o) (δ.layer_image space' j) (δ.jobs_image u') lm hm
  obtain ⟨k,_,o⟩ := width.1.1.2.2 n (fg.input_mem_of_pairMember e)
  obtain ⟨A,j⟩ := layer δ.source T n
  obtain ⟨D,d⟩ := jobs δ.source A k B
  exact ⟨δ.mem.mp (facts k A D o j d).1,fun _ _ _ e l h => (facts _ _ _ e l h).2⟩

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
