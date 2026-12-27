import Formalizations.CHBracket.StageLine

/-!
# Building a sequence meeting the graded tasks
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

namespace Grades
variable {C : S.Domain} {g₀ : Grades π w}

namespace Agenda
variable (b₀ : g₀.Agenda J p C)
include b₀

theorem step (book : π.Book w U) (space : g₀.Space X)
    (hn : S.mem n w) (l : g₀.Line J p C X U n H) :
    ∃ y, g₀.State X J p C n y ∧ ∀ j x, Rd_entry_d j x H → g₀.Step U n x y := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  by_cases emp : ∀ z, ¬ S.mem z n
  · obtain ⟨y,v⟩ := (kp_pair_l kp').total p C
    exact ⟨y,⟨p,b₀.first,C,(space _).mpr b₀.initial,v,b₀.start _ hn emp,
      fun _ => ⟨rfl,rfl⟩⟩,fun _ _ h => (emp _ ((l.dom _).mpr ⟨_,h⟩)).elim⟩
  obtain ⟨i,hi,sc⟩ := b₀.hw.exists_predecessor_of_mem_of_nonempty zf' hn
    (by by_contra h; exact emp fun z e => h ⟨z,e⟩)
  obtain ⟨x,e⟩ := (l.dom _).mp sc.predecessor_mem
  obtain ⟨q,hq,A,ha,k₀,t,_⟩ := l.atRow _ _ e
  obtain ⟨B,hb,g⟩ := g₀.room b₀.hw book space hn (H := H) (by
    intro j m
    obtain ⟨a,f⟩ := (l.dom _).mp m
    obtain ⟨s,hs,D,hD,d,_⟩ := l.atRow _ _ f
    exact ⟨a,s,D,f,d,hs,hD⟩) l.fn
  have sub := (g _ sc.predecessor_mem _ _ _ e k₀).1
  obtain ⟨r,v,a⟩ := b₀.move _ _ hi hn sc q A B hq ((space _).mp ha) ((space _).mp hb) sub t
  obtain ⟨y,o⟩ := (kp_pair_l kp').total r B
  refine ⟨y,⟨r,v.2.1,B,hb,o,a,fun d => (d _ sc.predecessor_mem).elim⟩,?_⟩
  intro j z jz s D r' B' f o'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S o o'
  have jn := (l.dom _).mpr ⟨z,jz⟩
  obtain ⟨u,d⟩ := g _ jn _ _ _ jz f
  refine ⟨u,d,?_⟩
  rcases (sc _).mp jn with ji|ji
  · obtain ⟨w',_,m⟩ := l.link _ _ _ _ ji jz e _ _ _ _ f k₀
    exact g₀.save_trans m (g₀.save_sub v w')
  obtain rfl := π.z.1.eq_of_same_members _ _ ji
  obtain rfl := l.fn.2 _ _ _ jz e
  obtain ⟨rfl,rfl⟩ := kpair_injective_l S f k₀
  exact v

theorem line (book : π.Book w U) (space : g₀.Space X) :
    ∃ H, g₀.Line J p C X U w H := by
  let I₀ := pairing π.z
  let ρ := ((((((((((((Definable.nilEnv π.k).push π.k).push w).push π.B).push π.R).push π.L).push g₀.E).push g₀.N).push U).push X).push J).push p).push C
  let φ : BinarySchema 12 := {
    code := closedₛ stageAppend_m (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read H y : φ.denote ρ H y ↔ Append_d I₀ π.k w π.B π.R π.L g₀.E g₀.N U X J p C H y :=
    readₛ stageAppend_sat_l I₀ π.z.1 ((ρ.push H).push y) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ow := b₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  obtain ⟨H,d,f,t⟩ := Characteristics.Towers.build π.z b₀.hw ow (g₀.State X J p C)
    (fun _ i x y => g₀.Step U i x y) φ ρ read
    (fun _ _ h m r s => b₀.step book space h ⟨m.1,m.2,r,s⟩)
  exact ⟨H,d.1,d.2,f,t⟩

end Agenda
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
