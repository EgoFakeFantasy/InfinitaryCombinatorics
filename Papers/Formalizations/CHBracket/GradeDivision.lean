import Formalizations.CHBracket.CutSiblings
import Formalizations.CHBracket.GradeSlice

/-!
# Moving binary predense families through the filtration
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

namespace Filtration
variable (π : Filtration S)

abbrev Divides (q r p) := Divides_d (S := S) π.B π.R q r p

theorem divide_above (jk : S.mem j π.k) (hp : π.Has p)
    (px : π.Cut j p x) (ly : π.Level j y) (lz : π.Level j z)
    (d : π.Divides y z x) (l : π.Meet p y q) (h : π.Meet p z r) :
    π.Divides q r p := by
  refine ⟨l.2.1,h.2.1,π.apart_mono ly.1 lz.1 l.1 h.1 l.2.2.1 h.2.2.1 d.2.2.1,?_⟩
  intro t ht tp
  obtain ⟨a,ta⟩ := π.cut (.inr jk) ht
  obtain ⟨b,hb,ba,e⟩ := d.2.2.2 a ta.1.1 (π.mono ht hp tp ta px)
  obtain ⟨c,bc⟩ := π.cut (.inr jk) hb
  obtain ⟨u,f,_⟩ := π.extend (.inr jk) ht ta bc.1 (bc.2.2 _ ta.1.1 ta.1 ba)
  have up := π.trans f.1 ht hp f.2.1 tp
  refine ⟨u,f.1,f.2.1,?_⟩
  rcases e with by'|bz
  · exact .inl (l.2.2.2 _ f.1 up (π.trans f.1 bc.1.1 ly.1 f.2.2.1 (bc.2.2 _ ly.1 ly by')))
  exact .inr (h.2.2.2 _ f.1 up (π.trans f.1 bc.1.1 lz.1 f.2.2.1 (bc.2.2 _ lz.1 lz bz)))

theorem divide_below (jk : S.mem j π.k) (hp : π.Has p) (hq : π.Has q) (hr : π.Has r)
    (px : π.Cut j p x) (qy : π.Cut j q y) (rz : π.Cut j r z)
    (apart : π.Apart y z) (d : π.Divides q r p) : π.Divides y z x := by
  refine ⟨π.mono hq hp d.1 qy px,π.mono hr hp d.2.1 rz px,apart,?_⟩
  intro t ht tx
  obtain ⟨a,ta⟩ := π.cut (.inr jk) ht
  obtain ⟨u,f,_⟩ := π.extend (.inr jk) hp px ta.1 (ta.2.2 _ px.1.1 px.1 tx)
  obtain ⟨b,hb,bu,e⟩ := d.2.2.2 _ f.1 f.2.1
  obtain ⟨c,bc⟩ := π.cut (.inr jk) hb
  have ca := bc.2.2 _ ta.1.1 ta.1 (π.trans hb f.1 ta.1.1 bu f.2.2.1)
  obtain ⟨v,g,_⟩ := π.extend (.inr jk) ht ta bc.1 ca
  refine ⟨v,g.1,g.2.1,?_⟩
  exact e.imp (fun bq => π.trans g.1 bc.1.1 qy.1.1 g.2.2.1 (π.mono hb hq bq bc qy))
    (fun br => π.trans g.1 bc.1.1 rz.1.1 g.2.2.1 (π.mono hb hr br bc rz))

theorem divide_later (bk : S.mem b π.k) (jb : j = b ∨ S.mem j b)
    (hp : π.Has p) (hq : π.Has q) (hr : π.Has r)
    (qx : π.Cut j q x) (ry : π.Cut j r y) (apart : π.Apart x y)
    (ps : π.Cut b p s) (qt : π.Cut b q t) (ru : π.Cut b r u)
    (d : π.Divides q r p) : π.Divides t u s :=
  π.divide_below bk hp hq hr ps qt ru
    (π.apart_mono qx.1.1 ry.1.1 qt.1.1 ru.1.1 (π.past (.inr bk) jb hq qt qx).2.1
      (π.past (.inr bk) jb hr ru ry).2.1 apart) d

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
