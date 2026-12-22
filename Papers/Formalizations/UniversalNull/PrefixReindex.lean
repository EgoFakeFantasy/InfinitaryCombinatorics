import Formalizations.UniversalNull.PrefixPieces

/-! The replacement rule has a uniform modulus on the whole keyed
space. Pulling a finite forest back along it again gives a finite forest. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (M : Structure.{u}) in
set_predicate Reindexed_d / reindexed_m (w P f p q) in M :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ∀ l ∈ w, ∀ y ∈ P, point_sat_l(f,k,x,l,y) →
    ∀ a, Forest.label_sat_l(q,k,x,a) ↔ Forest.label_sat_l(p,l,y,a)⟫

theoremₛ modulus (hw : M.IsOmega w) (power : pow P w) (prod : M.IsCartesianProduct pairs X w P) (hN : M.mem N w)
    (pieces : Pieces_d pairs w P X N f) (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ M.MemberSubset N m ∧
      ∀ k, M.mem k w → ∀ x, M.mem x P → ∀ l, M.mem l w → ∀ y, M.mem y P →
      Point_d M f k x l y → ∀ u, M.mem u P → CantorMass.Agree_d M m x u →
        ∃ v, M.mem v P ∧ Point_d M f k u l v ∧ CantorMass.Agree_d M n y v := by
  obtain_dep ⟨m,hm,nm,Nm,bound⟩ := depth Z hw hn hN
  refine ⟨m,hm,nm,Nm,?_⟩
  intro k hk x _ l _ y _ xy u hu agree
  obtain ⟨off,rule⟩ := pieces.2 k x l y xy
  by_cases kn : M.mem k N
  · obtain_dep ⟨i,hi,j,hj,⟨t,_,tx,ty⟩,all⟩ := rule kn
    have wo := hw.isOrdinal kp
    have iw := wo.transitive N hN i hi
    have jw := wo.transitive N hN j hj
    have im := (wo.mem hm).transitive.memberSubset (Nm i hi)
    obtain_dep ⟨s,hs,su⟩ := strip Z hw power (trim im agree)
    obtain_dep ⟨v,hv,sv⟩ := attach Z hw power jw y s
    obtain_dep ⟨r,ir,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hn)
    obtain_dep ⟨d,jd,_⟩ := ZF.ordinalAddition_existsUnique zf pairs j (wo.mem hn)
    have ts := (agreement Z hw iw hn ir tx su).mpr (trim (bound i hi r ir) agree)
    exact ⟨v,hv,all u hu v hv ⟨s,hs,su,sv⟩,
      trim (add_ge Z hw jw hn jd) ((agreement Z hw jw hn jd ty sv).mp ts)⟩
  obtain ⟨rfl,rfl⟩ := off (.inl kn)
  obtain_dep ⟨l,_,v,_,uv⟩ := point_at Z prod pieces hk hu
  obtain ⟨rfl,rfl⟩ := (pieces.2 k u l v uv).1 (.inl kn)
  exact ⟨u,hu,uv,trim nm agree⟩

theoremₛ reindex (hw : M.IsOmega w) (power : pow P w) (hN : M.mem N w)
    (sys : System_d pairs w P X T R b D V) (pieces : Pieces_d pairs w P X N f)
    (hp : M.mem p D) : ∃ q, M.mem q D ∧ Reindexed_d M w P f p q := by
  obtain_dep ⟨fp,n,hn,level⟩ := (sys.2.1 p).mp hp
  have ff := pieces.1.1.1
  obtainₛ q,fq,graph := ⟪r ∈ X ↦ a ∈ T | ∃ s, entry_sat_l(r,s,f) ∧ entry_sat_l(s,a,p)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨s,hs,rs⟩ := ff.2.2 r hr
    obtain_dep ⟨a,_,sa⟩ := fp.2.2 s hs
    exact ⟨a,s,rs,sa⟩
  case unique =>
    rintro r _ a c ⟨s,rs,sa⟩ ⟨t,rt,tc⟩
    exact fp.1.2 s a c sa ((ff.1.2 r t s rt rs) ▸ tc)
  case bound => exact fun _ _ _ ⟨_,_,e⟩ => fp.output_mem_of_pairMember e
  have read : Reindexed_d M w P f p q := by
    rintro k _ x _ l _ y _ ⟨r,s,rx,sy,rs⟩ a
    constructor
    · rintro ⟨u,ux,ua⟩
      obtain_dep ⟨_,t,ut,ta⟩ := (graph u a).mp ua
      have eq := (pairs).unique ux rx
      subst u
      exact ⟨s,sy,(ff.1.2 r t s ut rs) ▸ ta⟩
    rintro ⟨t,ty,ta⟩
    exact ⟨r,rx,(graph r a).mpr ⟨ff.input_mem_of_pairMember rs,s,rs,((pairs).unique ty sy) ▸ ta⟩⟩
  obtain_dep ⟨m,hm,nm,Nm,uniform⟩ := modulus Z hw power sys.1 hN pieces hn
  refine ⟨q,(sys.2.1 q).mpr ⟨fq,m,hm,?_,?_⟩,read⟩
  · intro k hk out x hx
    obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z sys.1 pieces hk hx
    obtain ⟨rfl,rfl⟩ := (pieces.2 k x l y xy).1 (.inl fun h => out (Nm k h))
    exact (read k hk x hx k hk x hx xy b).mpr (level.1 k hk (fun h => out (nm k h)) x hx)
  intro k hk x hx u hu xu a ax
  obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z sys.1 pieces hk hx
  obtain_dep ⟨v,hv,uv,yv⟩ := uniform k hk x hx l hl y hy xy u hu xu
  exact (read k hk u hu l hl v hv uv a).mpr
    (level.2 l hl y hy v hv yv a ((read k hk x hx l hl y hy xy a).mp ax))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
