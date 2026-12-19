import MorassComparisonRanks

/-! # Bound all newly missing coordinates by lower marks

A missing rank below the image of a strict predecessor either lies
under an earlier marked path or pulls back using recurrence. In the
latter case transport through the same gate supplies a preimage.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate RankBound_d / rankBound_m (F y v) in M :=
  ⟪∃ t ∈ y, ∃ c, rd_entry0_sat_l(t,c,F) ∧ (Same_d(v,c) ∨ v ∈ c)⟫

set_predicate GapsBelow_d / gapsBelow_m (F y a f) in M :=
  ⟪∀ x ∈ a, ∀ z, rd_entry0_sat_l(x,z,f) → ∀ v ∈ z,
    (∃ t, rd_entry0_sat_l(t,v,f)) ∨ RankBound_d(F,y,v)⟫

namespace ThreadRanks
variable (ranks : ThreadRanks Z G D h S u Q P T w F)
include ranks

theoremₛ fresh (yb : Rd_entry_d y b F) (qb : Rd_entry_d q b T)
    (lv : Rd_entry_d l v T) (n : ¬ RankBound_d F y v)
    (t : M.Domain) (mt : M.mem t Q) (tq : Below_d D t q) :
    ¬ UnderPath_d D l t := by
  obtain ⟨c,tc⟩ := ranks.num.image (ranks.sub _ mt)
  obtain ⟨s,sy,sc⟩ := ranks.lower yb tc ((ranks.num.order tc qb).mp tq) mt
  intro lt
  apply n
  refine ⟨s,sy,c,sc,?_⟩
  rcases lt with rfl|d
  · exact .inl (ranks.num.eq lv tc)
  exact .inr ((ranks.num.order lv tc).mp d)

theoremₛ gaps (yb : Rd_entry_d y b F) (qb : Rd_entry_d q b T)
    (recurs : Recurrent_d D h Q q k a) (gate : Gate_d D h P T w k f)
    (ab : Rd_entry_d a b f) : GapsBelow_d F y a f := by
  have num := ranks.num
  have mq := num.member qb
  have hq := num.path mq
  intro x xa z xz v vz
  by_cases n : RankBound_d F y v
  · exact .inr n
  obtain ⟨p,mp,d⟩ := num.trace mq recurs.1 (.inr xa)
  have hp := num.path mp
  have ne : p ≠ q := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (hp.eq d.entry recurs.1 ▸ xa)
  have r := d.toRay hq recurs.1 ne
  obtain ⟨c,pc⟩ := num.image mp
  obtain ⟨_,_,cell⟩ := num.cell (hq.idx recurs.1)
  obtain rfl := (gate.arrow num cell).eq xz (gate.prefix num ab qb d pc)
  obtain ⟨l,ml,lv⟩ := num.preimage (num.wo.transitive _ (num.level pc) _ vz)
  obtain ⟨t,_,s⟩ := recurs.pull num.toLimit ranks.line.chain hq hp (num.path ml)
    r ((num.order lv pc).mpr vz) (ranks.fresh yb qb lv n)
  exact .inl ⟨t,gate.prefix num ab qb s.shadow lv⟩

theoremₛ through (law : NodeLaws_d G h)
    (yb : Rd_entry_d y b F) (qb : Rd_entry_d q b T) (q₀ : Thread_d G D h S y q)
    (ih : M.mem i h) (m : Recorded_d G i h g) (xy : Rd_entry_d x y g)
    (ka : Located_d S i x k a) (gate : Gate_d D h P T w k f)
    (ab : Rd_entry_d a b f)
    (s : M.Domain) (sx : M.mem s x) (z d : M.Domain)
    (sz : Rd_entry_d s z g) (kd : Located_d S i s k d) :
    ∃ c, Rd_entry_d z c F ∧ Rd_entry_d d c f := by
  have yu := (ranks.rank.1.fn.bound_l yb).1
  have zy := (law.1 _ ih _ _ _ m xy s sx).2 _ sz
  have line := ranks.line
  obtain ⟨p,mp,p₀⟩ := line.get (line.nodes.1.transitive _ yu _ zy)
  obtain ⟨c,pc⟩ := ranks.num.image (ranks.sub _ mp)
  have ray := line.prep.ray line.toStage (line.nodes.2.2 _ yu).1 p₀ q₀ ih m xy sx sz kd ka
  exact ⟨c,ranks.value (line.nodes.1.transitive _ yu _ zy) p₀ pc,
    gate.prefix ranks.num ab qb ray.shadow pc⟩

end ThreadRanks

end InfinitaryCombinatorics.Jensen.Morass
