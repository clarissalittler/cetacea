# divides: Divisibility
needs: even_odd

`d` **divides** `n` when `n` is a multiple of `d`:

    Divides(d, n) means: exists k : Int, n = d * k

It is the definition of even with any number in place of the 2. The course
writes `d ∣ n`, with `d` first.

## int_divides_ninety: A multiple
theorem: int_divides_ninety : Divides(7, 91)

Which way around is it? `Divides(7, 91)` says that 91 is a multiple of 7.

### hint
`91 = 7 * 13`.

## int_divides_self_mul: Any multiple
theorem: int_divides_self_mul (d n : Int) : Divides(d, n * d + d)

### hint
Take a `d` out of `n * d + d`.
### hint
`exists n + 1`, and then `arith`.

## int_divides_add: A sum of multiples
theorem: int_divides_add (d a b : Int) : Divides(d, a) -> Divides(d, b) -> Divides(d, a + b)

You have done this one for `d = 2`.

### hint
From `a = d * j` and `b = d * k` you get `a + b = d * (j + k)`.
### hint
After naming `j + k`, use `rewrite hj` and `rewrite hk`, and then `arith`.

### done
`arith` treats `d * j` as one unknown thing, so it is best to put the
equations into the goal and let it multiply out.

### paper
Suppose that `d` divides `a` and that `d` divides `b`.
Then there are integers `j` and `k` with {{`a = d * j` and `b = d * k`|`d = a * j` and `d = b * k`|`a = d * j` and `b = d * j`}}.
Adding these, `a + b = d * j + d * k = d * (j + k)`.
Since `j + k` is an integer, `d` divides `a + b`.

## int_divides_trans: A chain
theorem: int_divides_trans (a b c : Int) : Divides(a, b) -> Divides(b, c) -> Divides(a, c)

If `a` divides `b` and `b` divides `c`, then `a` divides `c`. Say what you
know as two equations, and put one inside the other.

### hint
`b = a * j` and `c = b * k`, so `c = a * j * k`.
### hint
Rewrite with the equation for `c` first, then with the one for `b`.

### done
This property is called *transitivity*. It comes back in Relation World.

## int_divides_neg: Signs do not matter
theorem: int_divides_neg (d n : Int) : Divides(d, n) -> Divides(-d, n)

### hint
`n = d * k`. How do you write that as `-d` times something?

## int_six_even: Six and two
theorem: int_six_even (n : Int) : Divides(6, n) -> Even(n)

Even numbers are the multiples of 2, but `Even` and `Divides` are different
words with their own definitions. Take one apart and build the other.

### hint
`n = 6 * k = 2 * (3 * k)`.

## int_divides_combination: Any combination
theorem: int_divides_combination (d a b x y : Int) : Divides(d, a) -> Divides(d, b) -> Divides(d, a * x + b * y)

This is the most useful fact about divisibility: a common divisor of `a` and
`b` divides everything you can make from them. Euclid's algorithm depends on
it.

### hint
`a * x + b * y = d * j * x + d * k * y`. Take out the `d`.

### done
Next, some claims that may or may not be true.
