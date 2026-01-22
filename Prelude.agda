{-# OPTIONS --safe #-}
module Prelude where

open import Agda.Primitive public
  using    ( Level
  ; SSet )
  renaming ( lzero to ℓ-zero
  ; lsuc  to ℓ-suc
  ; _⊔_   to ℓ-max
  ; Set   to ityp
  ; Setω  to itypω )

record Lift {a} ℓ (A : Set a) : Set (ℓ-max a ℓ) where
  constructor lift
  field lower : A

lowersuc : {A : ityp ℓ-zero} {ℓ : Level} → Lift (ℓ-suc ℓ) A → Lift ℓ A
lowersuc (lift lower) = lift lower


open Lift public


open import Agda.Builtin.Nat public
  -- using (zero; suc)
  renaming (Nat to ℕ)

open import Agda.Builtin.Equality public

open import Agda.Primitive as Prim public
  using    (Level; _⊔_; Setω)

open import Agda.Builtin.Sigma public

open import Agda.Builtin.List public using (List; []; _∷_)


data ⊥ {ℓ : Level} : Set ℓ where

open import Agda.Builtin.Unit public
  renaming (⊤ to builtin⊤; tt to builtintt)

⊤ : {ℓ : Level} → Set ℓ
⊤ {ℓ} = Lift ℓ builtin⊤

tt : {ℓ : Level} → ⊤ {ℓ}
tt = lift builtintt

open import Agda.Builtin.Equality public

subst : ∀{ℓ ℓ'}{A : Set ℓ} (P : A → Set ℓ') {x y : A} → x ≡ y → P x → P y
subst P refl p = p

private
  variable
    ℓ ℓ' : Level



natRec : {A : Set ℓ} → (A → A) → A → ℕ → A
natRec s n zero = n
natRec s n (suc m) = s (natRec s n m)


natElim : {A : ℕ → Set ℓ} → ((n : ℕ) → A n → A (suc n)) → A zero →
  (n : ℕ) → A n
natElim s z zero = z
natElim s z (suc m) = s m (natElim s z m)

infix 2 Σ-syntax
Σ-syntax : (A : Set ℓ) → (A → Set ℓ') → Set (ℓ ⊔ ℓ')
Σ-syntax = Σ
syntax Σ-syntax A (λ x → B) = Σ⟨ x ∶ A ⟩ B

_×_ : ∀ (A : Set ℓ) (B : Set ℓ') → Set (ℓ ⊔ ℓ')
A × B = Σ⟨ x ∶ A ⟩ B

ΣE : {A : ityp ℓ} {B : A → ityp ℓ'} {C : Σ A B → ityp (ℓ-suc (ℓ ⊔ ℓ'))}
  → ((x : A) → (y : B x) → C (x , y))
  → (z : Σ A B) → C z
ΣE f (x , y) = f x y


module _ {ℓ} {A : ityp ℓ} where
  len : List A → ℕ
  len [] = 0
  len (x ∷ xs) = 1 + len xs

  Listelim : ∀ {ℓ'} {B : List A → ityp ℓ'}
    → B []
    → (∀ {a l} → B l → B (a ∷ l))
    → ∀ l → B l
  Listelim b _ [] = b
  Listelim {B = B} b[] b (a ∷ l) = b (Listelim {B = B} b[] b l )


module _ {A : ityp ℓ} {B : ityp ℓ'} where
  map : (A → B) → List A → List B
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs
  
  foldr : (A → B → B) → B → List A → B
  foldr c n []       = n
  foldr c n (x ∷ xs) = c x (foldr c n xs)


data Bool {ℓ : Level} : ityp ℓ where
  false true : Bool


infix 0 if_then_else_

if_then_else_ : {A : Bool {ℓ} → ityp ℓ} → (b : Bool) → A true → A false → A b
if true  then t else f = t
if false then t else f = f


¬_ : Bool {ℓ} → Bool {ℓ}
¬ true = false
¬ false = true

data Dec (P : ityp ℓ) : ityp ℓ where
  yes : ( p :   P) → Dec P
  no  : (¬p : (P → ⊥ {ℓ})) → Dec P


⊥? : List (⊥ {ℓ})
⊥? = []

⊤? : List (⊤ {ℓ})
⊤? = tt ∷ []

Bool? : List (Bool {ℓ})
Bool? = false ∷ true ∷ []



elimΣ : ∀{ℓ} {A : ityp ℓ} {B : A → ityp ℓ} {C : Σ A B → ityp ℓ}
  → ((x : A) → (y : B x) → C (x , y))
  → (z : Σ A B) → C z
elimΣ f (x , y) = f x y

data W {ℓ : Level} (A : ityp ℓ) (B : A → ityp ℓ) : ityp ℓ where
  sup : (a : A) → ((b : B a) → W A B) → W A B


fstW : {A : ityp ℓ} {B : A → ityp ℓ} → W A B → A
fstW (sup a x) = a

sndW : {A : ityp ℓ} {B : A → ityp ℓ} → (w : W A B) → (B (fstW w) → W A B)
sndW (sup a f) = f


elimW
  : {A : Set ℓ}
  → {B : A → Set ℓ}
  → {P : W A B → Set ℓ'}
  → ((a : A) (f : B a → W A B) → (g : (b : B a) → P (f b)) → P (sup a f))
  → (w : W A B)
  → P w
elimW {P = P} step (sup a f) = step a f (λ b → elimW {P = P} step (f b))

recW
  : {A : Set ℓ} {B : A → Set ℓ}
  → {C : Set ℓ'}
  → ((a : A) (g : B a → C) → C)
  → W A B → C
recW step = elimW (λ a f ih → step a (λ b → ih b))

