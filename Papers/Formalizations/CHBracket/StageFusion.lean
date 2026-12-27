import Formalizations.CHBracket.StageRead

/-!
# A lower bound visiting every graded task

At a used coordinate each fixed level is requested eventually. At a
coordinate at which no term changes, every descending step preserves
every level. The initial finite budget survives in the limit.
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

include Z in
theoremₛ later_three (hw : S.IsOmega w) (hi : S.mem i w) (hj : S.mem j w) (hm : S.mem m w) :
    ∃ n, S.mem n w ∧ S.mem i n ∧ S.mem j n ∧ S.mem m n := by
  have o := hw.isOrdinal kp
  have upper {a b} (ha : S.mem a w) (hb : S.mem b w) :
      ∃ c, S.mem c w ∧ S.mem a c ∧ S.mem b c := by
    rcases o.compare_eq_l Z.1 ha hb with rfl|l|l
    · obtain ⟨c,t,k⟩ := hw.1.2 _ ha
      exact ⟨c,k,t.predecessor_mem,t.predecessor_mem⟩
    · obtain ⟨c,t,k⟩ := hw.1.2 _ hb
      exact ⟨c,k,(t _).mpr (.inl l),t.predecessor_mem⟩
    obtain ⟨c,t,k⟩ := hw.1.2 _ ha
    exact ⟨c,k,t.predecessor_mem,(t _).mpr (.inl l)⟩
  obtain ⟨c,k,a,b⟩ := upper hi hj
  obtain ⟨n,l,d,e⟩ := upper k hm
  exact ⟨n,l,(o.mem l).transitive _ d _ a,(o.mem l).transitive _ d _ b,e⟩

namespace Grades
variable {C : S.Domain} {g₀ : Grades π w}

namespace Line
variable (l₀ : g₀.Line J p C X U w H)
include l₀

theorem stable (hw : S.IsOmega w) (book : π.Book w U) (read : l₀.Projects F) :
    g₀.StableRows F := by
  have dec := l₀.decreasing read
  refine ⟨dec,?_⟩
  intro k ek m hm
  by_cases nz : ∃ a, S.mem a m
  · by_cases active : ∃ i q, Rd_entry_d i q F ∧ π.Change q k
    · obtain ⟨i,q,e,c⟩ := active
      obtain ⟨x,A,t,v,hq,_⟩ := l₀.record read e
      obtain ⟨f,d⟩ := book.total q hq
      obtain ⟨r,hr,b⟩ := (book.lists _ _ d).2 _ (g₀.below ek) c
      obtain ⟨n,hn,l,s,u⟩ := later_three π.z hw ((l₀.dom _).mpr ⟨x,t⟩) hr hm
      obtain ⟨y,j⟩ := (l₀.dom _).mp hn
      obtain ⟨p',hp,B,_,o,_⟩ := l₀.atRow _ _ j
      obtain ⟨a,am⟩ := nz
      have z := (l₀.link _ _ _ _ l t j _ _ _ _ v o).2.1 _ d _ s _ ek b _ u _ am
      exact ⟨n,hn,p',hp,(read _ _).mpr ⟨y,B,j,o⟩,l₀.stays read j o ek hm z⟩
    obtain ⟨i,_,hi⟩ := hw.1.1
    obtain ⟨x,l⟩ := (l₀.dom _).mp hi
    obtain ⟨q,hq,A,_,b,_⟩ := l₀.atRow _ _ l
    have eq := (read _ _).mpr ⟨x,A,l,b⟩
    refine ⟨i,hi,q,hq,eq,?_⟩
    intro n hn s r hr e
    exact g₀.no_change ek hm hq hr (dec _ hi _ hn s _ hq _ hr eq e) (fun u => active ⟨n,r,e,u⟩)
  obtain ⟨i,_,hi⟩ := hw.1.1
  obtain ⟨x,l⟩ := (l₀.dom _).mp hi
  obtain ⟨q,hq,A,_,b,_⟩ := l₀.atRow _ _ l
  have eq := (read _ _).mpr ⟨x,A,l,b⟩
  exact ⟨i,hi,q,hq,eq,fun _ hn s _ hr e => g₀.keep_zero ek hm (fun _ a => nz ⟨_,a⟩)
    hq hr (dec _ hi _ hn s _ hq _ hr eq e)⟩

end Line

theorem Agenda.fuse (b₀ : g₀.Agenda J p C) (counted : π.Counted w) (fusion : g₀.Fusion) :
    ∃ r, g₀.Save C p r ∧ ∀ n, S.mem n w → ∃ q A, π.Has q ∧ g₀.Budget A ∧
      g₀.Task J n A q ∧ g₀.Save A q r := by
  obtain ⟨U,book⟩ := π.book counted
  obtain ⟨X,space⟩ := g₀.space
  obtain ⟨H,h⟩ := b₀.line book space
  obtain ⟨F,f,read⟩ := h.project
  obtain ⟨r,hr,s⟩ := fusion F f (h.stable b₀.hw book read)
  have step n (hn : S.mem n w) : ∃ q A, π.Has q ∧ g₀.Budget A ∧ g₀.Task J n A q ∧
      g₀.Save A q r ∧ ((∀ z, ¬ S.mem z n) → q = p ∧ A = C) := by
    obtain ⟨x,v⟩ := (h.dom _).mp hn
    obtain ⟨q,hq,A,m,t,j,em⟩ := h.atRow _ _ v
    have u := s n hn q hq ((read _ _).mpr ⟨x,A,v,t⟩)
    exact ⟨q,A,hq,(space _).mp m,j,⟨hq,hr,u.1,fun _ ek _ hm a =>
      u.2 _ ek _ hm (h.stays read v t ek hm a)⟩,em⟩
  obtain ⟨o,e,ho⟩ := b₀.hw.1.1
  obtain ⟨q,A,_,_,_,d,v⟩ := step o ho
  obtain ⟨rfl,rfl⟩ := v e
  refine ⟨r,d,?_⟩
  intro n hn
  obtain ⟨x,B,hx,a,t,u,_⟩ := step n hn
  exact ⟨x,B,hx,a,t,u⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
